module CombinedQuotation.Hilbert.FullAbstraction where

open import Bimodal.Hilbert as H
open import Bimodal.Hilbert.Instantiation using (instance-of)
open import Bimodal.Hilbert.Properties using (box-canonicity; compose-β)
open import Bimodal.Hilbert.ContextualEquivalence using (Context; runtime; hole; left; right; plug)
open import CombinedQuotation.Hilbert using (Object; module Interpretation)
open import SystemF using (Closed)
open import Data.Nat.Base using (ℕ; zero)
open import Data.Product using (proj₁; proj₂) renaming (_,_ to _,ₚ_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

private variable A B D : Ty

-- A runtime context can be presented to the model as one closed observer.
abstract-context : Context runtime A B → ⊢ A ⇒ B
abstract-context hole = id
abstract-context (left c x) = s · abstract-context c · (k · x)
abstract-context (right f c) = compose f (abstract-context c)

context-β : (c : Context runtime A B) (x : ⊢ A) → abstract-context c · x —↠ plug c x
context-β hole x = step β-s (step β-k done)
context-β (left c y) x = step β-s (trans* (app₁* (context-β c x)) (app₂* (step β-k done)))
context-β (right f c) x = trans* (compose-β f (abstract-context c) x) (app₂* (context-β c x))

module Model (atoms : ℕ → Object) where
  open Interpretation atoms
  open Asm using (_≃_; module At)
  open Object using (asm)

  -- Reduce the test to nec E p and read the System F program stored for p.
  observe : ⊢ ⊠ ⊤ → Closed (Object.ty ⟦ ⊤ ⟧)
  observe t = literal (proj₁ (box-canonicity t))

  ContextuallyEqual : (t u : ⊢ A) → Set
  ContextuallyEqual {A} t u = (c : Context runtime A (⊠ ⊤)) → observe (plug c t) ≡ observe (plug c u)

  private
    stored-name : (t : ⊢ ⊠ ⊤) (n : ℕ) → Asm.term (Asm.map (denote t) n tt) ≡ observe t
    stored-name t n = proj₁ (section-steps (proj₂ (box-canonicity t)) n tt)

  same-observation : (t u : ⊢ ⊠ ⊤) → denote t ≃ denote u → observe t ≡ observe u
  same-observation t u e = trans (sym (stored-name t zero)) (trans (proj₁ (e zero tt)) (stored-name u zero))

  -- At ⊠ ⊤ the stored name and the unique unit value determine the section.
  observation⇒stagewise : (t u : ⊢ ⊠ ⊤) → observe t ≡ observe u → denote t ≃ denote u
  observation⇒stagewise t u e n tt = trans (stored-name t n) (trans e (sym (stored-name u n))) ,ₚ refl

  private
    apply-cong : {f g : ⊢ A ⇒ B} {x y : ⊢ A} →
      denote f ≃ denote g → denote x ≃ denote y → denote (f · x) ≃ denote (g · y)
    apply-cong {A} {B} {f} {g} e d n a =
      Asm.Implication.apply-respects (asm ⟦ A ⟧) (asm ⟦ B ⟧) (Asm.map (denote f) n a)
        (Asm.map (denote g) n a) (e n a) (d n a)

    plug-cong : (c : Context runtime A B) {x y : ⊢ A} →
      denote x ≃ denote y → denote (plug c x) ≃ denote (plug c y)
    plug-cong hole e = e
    plug-cong (left {B = B} c x) {t} {u} e =
      apply-cong {f = plug c t} {g = plug c u} {x} {x} (plug-cong c {t} {u} e) (λ n _ → At.refl (asm ⟦ B ⟧) n)
    plug-cong {B = B} (right {B = D} f c) {t} {u} e =
      apply-cong {f = f} {f} {plug c t} {plug c u} (λ n a → At.refl (asm ⟦ D ⇒ B ⟧) n {x = Asm.map (denote f) n a}) (plug-cong c {t} {u} e)

  adequate : (t u : ⊢ A) → denote t ≃ denote u → ContextuallyEqual t u
  adequate t u e c = same-observation (plug c t) (plug c u) (plug-cong c {t} {u} e)

-- Choose the context after substitution and compile both payloads at the same atom valuation.
ContextualAtAllInstances : (t u : ⊢ A) → Set₁
ContextualAtAllInstances t u = ∀ σ (atoms : ℕ → Object) →
  Model.ContextuallyEqual atoms (instance-of σ t) (instance-of σ u)

StagewiseAtAllInstances : (t u : ⊢ A) → Set₁
StagewiseAtAllInstances t u = ∀ σ (atoms : ℕ → Object) →
  let open Interpretation atoms in denote (instance-of σ t) Asm.≃ denote (instance-of σ u)

stagewise⇒contextual : (t u : ⊢ A) → StagewiseAtAllInstances t u → ContextualAtAllInstances t u
stagewise⇒contextual t u h σ atoms = Model.adequate atoms (instance-of σ t) (instance-of σ u) (h σ atoms)

-- The identity context suffices at the observation type.
contextual⇒stagewise-at-observation : (t u : ⊢ ⊠ ⊤) → ContextualAtAllInstances t u → StagewiseAtAllInstances t u
contextual⇒stagewise-at-observation t u h σ atoms =
  Model.observation⇒stagewise atoms (instance-of σ t) (instance-of σ u) (h σ atoms hole)
