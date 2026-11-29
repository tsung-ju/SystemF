module Bimodal.Hilbert.Properties where

open import Bimodal.Hilbert
open import Bimodal.Hilbert.Confluence public using (confluence; unique-normal-form)
open import Bimodal.Hilbert.StrongNormalization public using (StronglyNormalizing; sn; strong-normalization)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private variable
  A B C : Ty
  q : Mode

-- Positive normal forms are introductions. At arrow types the only closed
-- normal forms are combinator heads waiting for more arguments.
mutual
  data Normal : ∀ {A} → ⊢ A → Set where
    nf-unit : Normal unit
    nf-pair : ∀ {x : ⊢ A} {y : ⊢ B} → Normal x → Normal y → Normal (pair · x · y)
    nf-nec : ∀ {t : ⊢ A} → Normal (nec q t)
    nf-neutral : ∀ {f : ⊢ A ⇒ B} → Neutral f → Normal f

  data Neutral : ∀ {A B} → ⊢ A ⇒ B → Set where
    ne-k : Neutral (k {A} {B})
    ne-k₁ : ∀ {x : ⊢ A} → Normal x → Neutral (k {B = B} · x)
    ne-s : Neutral (s {A} {B} {C})
    ne-s₁ : ∀ {f : ⊢ A ⇒ B ⇒ C} → Normal f → Neutral (s · f)
    ne-s₂ : ∀ {f : ⊢ A ⇒ B ⇒ C} {g} → Normal f → Normal g → Neutral (s · f · g)
    ne-pair : Neutral (pair {A} {B})
    ne-pair₁ : ∀ {x : ⊢ A} → Normal x → Neutral (pair {B = B} · x)
    ne-fst : Neutral (fst {A} {B})
    ne-snd : Neutral (snd {A} {B})
    ne-K : Neutral (K {A} {B} q)
    ne-K₁ : ∀ {x : ⊢ Box q (A ⇒ B)} → Normal x → Neutral (K q · x)
    ne-eval : Neutral (eval {A})
    ne-four-E : Neutral (four-E {A})
    ne-löb : Neutral (löb {A})
    ne-forget : Neutral (forget {A})
    ne-box-code : Neutral (box-code {A})
    ne-code-box : Neutral (code-box {A})

mutual
  normal-irreducible : ∀ {t : ⊢ A} → Normal t → Irreducible t
  normal-irreducible nf-unit ()
  normal-irreducible (nf-pair x y) (ξ-app₁ (ξ-app₁ ()))
  normal-irreducible (nf-pair x y) (ξ-app₁ (ξ-app₂ h)) = normal-irreducible x h
  normal-irreducible (nf-pair x y) (ξ-app₂ h) = normal-irreducible y h
  normal-irreducible nf-nec ()
  normal-irreducible (nf-neutral e) h = neutral-irreducible e h

  neutral-irreducible : ∀ {f : ⊢ A ⇒ B} → Neutral f → Irreducible f
  neutral-irreducible ne-k ()
  neutral-irreducible (ne-k₁ x) (ξ-app₁ ())
  neutral-irreducible (ne-k₁ x) (ξ-app₂ h) = normal-irreducible x h
  neutral-irreducible ne-s ()
  neutral-irreducible (ne-s₁ f) (ξ-app₁ ())
  neutral-irreducible (ne-s₁ f) (ξ-app₂ h) = normal-irreducible f h
  neutral-irreducible (ne-s₂ f g) (ξ-app₁ (ξ-app₁ ()))
  neutral-irreducible (ne-s₂ f g) (ξ-app₁ (ξ-app₂ h)) = normal-irreducible f h
  neutral-irreducible (ne-s₂ f g) (ξ-app₂ h) = normal-irreducible g h
  neutral-irreducible ne-pair ()
  neutral-irreducible (ne-pair₁ x) (ξ-app₁ ())
  neutral-irreducible (ne-pair₁ x) (ξ-app₂ h) = normal-irreducible x h
  neutral-irreducible ne-fst ()
  neutral-irreducible ne-snd ()
  neutral-irreducible ne-K ()
  neutral-irreducible (ne-K₁ x) (ξ-app₁ ())
  neutral-irreducible (ne-K₁ x) (ξ-app₂ h) = normal-irreducible x h
  neutral-irreducible ne-eval ()
  neutral-irreducible ne-four-E ()
  neutral-irreducible ne-löb ()
  neutral-irreducible ne-forget ()
  neutral-irreducible ne-box-code ()
  neutral-irreducible ne-code-box ()

data Normalizes (t : ⊢ A) : Set where
  nf : ∀ {v} → t —↠ v → Normal v → Normalizes t

Progress : ⊢ A → Set
Progress t = Normal t ⊎ (Σ _ λ u → t —→ u)

private
  reduces : ∀ {t u : ⊢ A} → t —→ u → Progress t
  reduces h = inj₂ (_ , h)

  apply-normal : ∀ {f : ⊢ A ⇒ B} {x} → Neutral f → Normal x → Progress (f · x)
  apply-normal ne-k x = inj₁ (nf-neutral (ne-k₁ x))
  apply-normal (ne-k₁ _) _ = reduces β-k
  apply-normal ne-s f = inj₁ (nf-neutral (ne-s₁ f))
  apply-normal (ne-s₁ f) g = inj₁ (nf-neutral (ne-s₂ f g))
  apply-normal (ne-s₂ _ _) _ = reduces β-s
  apply-normal ne-pair x = inj₁ (nf-neutral (ne-pair₁ x))
  apply-normal (ne-pair₁ x) y = inj₁ (nf-pair x y)
  apply-normal ne-fst (nf-pair _ _) = reduces β-fst
  apply-normal ne-snd (nf-pair _ _) = reduces β-snd
  apply-normal ne-K f = inj₁ (nf-neutral (ne-K₁ f))
  apply-normal (ne-K₁ nf-nec) nf-nec = reduces β-K
  apply-normal ne-eval nf-nec = reduces β-eval
  apply-normal ne-four-E nf-nec = reduces β-four-E
  apply-normal ne-löb nf-nec = reduces β-löb
  apply-normal ne-forget nf-nec = reduces β-forget
  apply-normal ne-box-code nf-nec = reduces β-box-code
  apply-normal ne-code-box nf-nec = reduces β-code-box

-- Contract an exposed head before entering an argument it can erase or copy.
progress : (t : ⊢ A) → Progress t
progress (k · x · y) = reduces β-k
progress (s · f · g · x) = reduces β-s
progress (fst · (pair · x · y)) = reduces β-fst
progress (snd · (pair · x · y)) = reduces β-snd
progress (f · x) with progress f
... | inj₂ (_ , h) = reduces (ξ-app₁ h)
... | inj₁ (nf-neutral n) with progress x
...   | inj₂ (_ , h) = reduces (ξ-app₂ h)
...   | inj₁ m = apply-normal n m
progress k = inj₁ (nf-neutral ne-k)
progress s = inj₁ (nf-neutral ne-s)
progress unit = inj₁ nf-unit
progress pair = inj₁ (nf-neutral ne-pair)
progress fst = inj₁ (nf-neutral ne-fst)
progress snd = inj₁ (nf-neutral ne-snd)
progress (K q) = inj₁ (nf-neutral ne-K)
progress eval = inj₁ (nf-neutral ne-eval)
progress four-E = inj₁ (nf-neutral ne-four-E)
progress löb = inj₁ (nf-neutral ne-löb)
progress forget = inj₁ (nf-neutral ne-forget)
progress box-code = inj₁ (nf-neutral ne-box-code)
progress code-box = inj₁ (nf-neutral ne-code-box)
progress (nec q x) = inj₁ nf-nec
progress (fix f) = reduces β-fix

normalize : (t : ⊢ A) → Normalizes t
normalize t = run t (strong-normalization t)
  where
    run : (t : ⊢ A) → StronglyNormalizing t → Normalizes t
    run t (sn next) with progress t
    ... | inj₁ n = nf done n
    ... | inj₂ (u , h) with run u (next h)
    ...   | nf rs n = nf (step h rs) n

irreducible-normal : ∀ {t : ⊢ A} → Irreducible t → Normal t
irreducible-normal {t = t} stuck with progress t
... | inj₁ n = n
... | inj₂ (_ , h) = ⊥-elim (stuck h)

irreducible-neutral : ∀ {f : ⊢ A ⇒ B} → Irreducible f → Neutral f
irreducible-neutral h with irreducible-normal h
... | nf-neutral e = e

-- Both boxes have the same canonical-form theorem. The witness is literal syntax.
box-canonicity : (t : ⊢ Box q A) → Σ _ λ x → t —↠ nec q x
box-canonicity t with normalize t
... | nf rs nf-nec = _ , rs

unique-box-payload : ∀ {t : ⊢ Box q A} {x y} → t —↠ nec q x → t —↠ nec q y → x ≡ y
unique-box-payload r r′ with unique-normal-form r r′ (normal-irreducible nf-nec) (normal-irreducible nf-nec)
... | refl = refl

private
  open import Relation.Binary.Reasoning.Syntax as Reasoning using ()
  module _ {A : Ty} where
    open Reasoning.begin-syntax (_—↠_ {A}) (λ h → h) public
    open Reasoning.end-syntax (_—↠_ {A}) done public
    infixr 2 step-—↠ step-—→
    step-—↠ = Reasoning.forward (_—↠_ {A}) _—↠_ trans*
    step-—→ = Reasoning.forward (_—↠_ {A}) _—↠_ step
    syntax step-—↠ t rest r = t —↠⟨ r ⟩ rest
    syntax step-—→ t rest h = t —→⟨ h ⟩ rest

compose-β : (g : ⊢ B ⇒ C) (f : ⊢ A ⇒ B) (x : ⊢ A) → compose g f · x —↠ g · (f · x)
compose-β g f x = step β-s (step (ξ-app₁ β-k) done)

four-I-β : (x : ⊢ A) → four-I · nec I x —↠ nec I (nec I x)
four-I-β x =
  begin
    four-I · nec I x
  —↠⟨ compose-β forget box-code (nec I x) ⟩
    forget · (box-code · nec I x)
  —→⟨ ξ-app₂ β-box-code ⟩
    forget · nec E (nec I x)
  —→⟨ β-forget ⟩
    nec I (nec I x)
  ∎

mixed-löb-β : (f : ⊢ □ A ⇒ A) → mixed-löb · nec E f —↠ nec E (f · nec I (fix f))
mixed-löb-β f =
  begin
    mixed-löb · nec E f
  —→⟨ β-s ⟩
    K E · nec E f · (compose box-code (compose löb forget) · nec E f)
  —↠⟨ app₂* (compose-β box-code (compose löb forget) (nec E f)) ⟩
    K E · nec E f · (box-code · (compose löb forget · nec E f))
  —↠⟨ app₂* (app₂* (compose-β löb forget (nec E f))) ⟩
    K E · nec E f · (box-code · (löb · (forget · nec E f)))
  —→⟨ ξ-app₂ (ξ-app₂ (ξ-app₂ β-forget)) ⟩
    K E · nec E f · (box-code · (löb · nec I f))
  —→⟨ ξ-app₂ (ξ-app₂ β-löb) ⟩
    K E · nec E f · (box-code · nec I (fix f))
  —→⟨ ξ-app₂ β-box-code ⟩
    K E · nec E f · nec E (nec I (fix f))
  —→⟨ β-K ⟩
    nec E (f · nec I (fix f))
  ∎
