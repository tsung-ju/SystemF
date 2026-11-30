module S4.Adequacy where

open import S4.Logic
open import S4.SystemF using (Types; module Target)
open import S4.Assemblies using (Assembly; module Interpretation; module _⟶_)
open import S4.Observation
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Empty as E
import Data.Unit.Base as U
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
import SystemF as F
import SelfInterpreter as BP

private variable A B : Formula

private
  empty-atom : ∀ {X} → Assembly X
  empty-atom = record
    { values = Eq.setoid E.⊥ ; Real = λ _ ()
    ; cover = λ () ; transport = λ { {x = ()} } ; expand = λ { {x = ()} } }

module Model (types : Types) (atoms : ∀ p → Assembly (types p)) where
  open Interpretation types atoms
  open Target types
  open Assembly using (El; _≈_)

  denote : ⊢ A → El ⟦ A ⟧
  denote d = proj₁ (soundness d)

  -- Relate independently evaluated source values to the assembly semantics.
  -- At a box, execution and denotation must agree on the compiled payload.
  private
    Related : ∀ A → Value A → El ⟦ A ⟧ → Set
    Related (atom _) _ _ = U.⊤
    Related ⊤ _ _ = U.⊤
    Related (A ⇒ B) f g = ∀ {x y} → Related A x y → Related B (f x) (_⟶_.apply g y)
    Related (A ∧ B) (a , b) (x , y) = Related A a x × Related B b y
    Related (□ A) (t , a) (m , x , r) = compile t ≡ m × Related A a x

    fundamental : (d : ⊢ A) → Related A (eval d) (denote d)
    fundamental k a b = a
    fundamental s f g a = f a (g a)
    fundamental unit = U.tt
    fundamental pair a b = a , b
    fundamental fst = proj₁
    fundamental snd = proj₂
    fundamental K (e , f) (j , a) = Eq.cong₂ F._·_ e j , f a
    fundamental T = proj₂
    fundamental four {x = t , a} (e , r) = Eq.cong _ e , e , r
    fundamental (nec d) = refl , fundamental d
    fundamental (f · x) = fundamental f (fundamental x)

  -- The quote read by the source observer is reached by the actual tracker.
  computes-observation : (t : ⊢ □ ⊤) → compile t F.—↠ BP.`quote (observe types t)
  computes-observation t rewrite proj₁ (fundamental t) = proj₂ (soundness t)

  private
    plug-cong : (c : Context A B) (t u : ⊢ A) → _≈_ ⟦ A ⟧ (denote t) (denote u) →
      _≈_ ⟦ B ⟧ (denote (plug c t)) (denote (plug c u))
    plug-cong hole t u e = e
    plug-cong (left c x) t u e = plug-cong c t u e (denote x)
    plug-cong (right f c) t u e = _⟶_.congruent (denote f) (plug-cong c t u e)

  observes-equal : (t u : ⊢ A) → _≈_ ⟦ A ⟧ (denote t) (denote u) → (c : Context A (□ ⊤)) →
    observe types (plug c t) ≡ observe types (plug c u)
  observes-equal t u e c = Eq.trans (proj₁ (fundamental (plug c t)))
    (Eq.trans (proj₁ (plug-cong c t u e)) (Eq.sym (proj₁ (fundamental (plug c u)))))

ContextuallyEqual : ⊢ A → ⊢ A → Set
ContextuallyEqual {A} t u = ∀ σ types (c : Context (instantiate σ A) (□ ⊤)) →
  observe types (plug c (instance-of σ t)) ≡ observe types (plug c (instance-of σ u))

AssemblyEqual : ⊢ A → ⊢ A → Set₁
AssemblyEqual {A} t u = ∀ σ types atoms →
  let open Model types atoms
      open Interpretation types atoms
  in Assembly._≈_ ⟦ instantiate σ A ⟧ (denote (instance-of σ t)) (denote (instance-of σ u))

assembly⇒contextual : (t u : ⊢ A) → AssemblyEqual t u → ContextuallyEqual t u
assembly⇒contextual t u equal σ types c = Model.observes-equal types atoms (instance-of σ t) (instance-of σ u)
  (equal σ types atoms) c
  where
    -- The observation depends on the target types alone.
    atoms : ∀ p → Assembly (types p)
    atoms p = empty-atom
