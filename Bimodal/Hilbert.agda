module Bimodal.Hilbert where

open import Bimodal.Formula public
open import Data.Empty using (⊥)

private variable A B C : Ty

-- Derivations are closed. Necessitation quotes the particular derivation.
infix 3 ⊢_
infixl 8 _·_
data ⊢_ : Ty → Set where
  k : ⊢ A ⇒ B ⇒ A
  s : ⊢ (A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C
  unit : ⊢ ⊤
  pair : ⊢ A ⇒ B ⇒ A × B
  fst : ⊢ A × B ⇒ A
  snd : ⊢ A × B ⇒ B

  K : (q : Mode) → ⊢ Box q (A ⇒ B) ⇒ Box q A ⇒ Box q B
  eval : ⊢ ⊠ A ⇒ A
  four-E : ⊢ ⊠ A ⇒ ⊠ (⊠ A)
  -- igfix produces a name when given the name of a program.
  löb : ⊢ □ (□ A ⇒ A) ⇒ □ A
  forget : ⊢ ⊠ A ⇒ □ A
  box-code : ⊢ □ A ⇒ ⊠ (□ A)
  code-box : ⊢ □ A ⇒ □ (⊠ A)

  _·_ : ⊢ A ⇒ B → ⊢ A → ⊢ B
  nec : (q : Mode) → ⊢ A → ⊢ Box q A
  -- gfix runs a closed program on the name of its own fixed point.
  fix : (⊢ □ A ⇒ A) → ⊢ A

-- Applications compute on either side. A quotation records its exact proof.
infix 3 _—→_ _—↠_
data _—→_ : ∀ {A} → ⊢ A → ⊢ A → Set where
  β-k : ∀ {x : ⊢ A} {y : ⊢ B} → k · x · y —→ x
  β-s : ∀ {f : ⊢ A ⇒ B ⇒ C} {g : ⊢ A ⇒ B} {x} → s · f · g · x —→ f · x · (g · x)
  β-fst : ∀ {x : ⊢ A} {y : ⊢ B} → fst · (pair · x · y) —→ x
  β-snd : ∀ {x : ⊢ A} {y : ⊢ B} → snd · (pair · x · y) —→ y

  β-K : ∀ {q} {f : ⊢ A ⇒ B} {x} → K q · nec q f · nec q x —→ nec q (f · x)
  β-eval : ∀ {x : ⊢ A} → eval · nec E x —→ x
  β-four-E : ∀ {x : ⊢ A} → four-E · nec E x —→ nec E (nec E x)
  β-forget : ∀ {x : ⊢ A} → forget · nec E x —→ nec I x
  β-box-code : ∀ {x : ⊢ A} → box-code · nec I x —→ nec E (nec I x)
  β-code-box : ∀ {x : ⊢ A} → code-box · nec I x —→ nec I (nec E x)
  β-löb : ∀ {f : ⊢ □ A ⇒ A} → löb · nec I f —→ nec I (fix f)
  β-fix : ∀ {f : ⊢ □ A ⇒ A} → fix f —→ f · nec I (fix f)

  ξ-app₁ : ∀ {f g : ⊢ A ⇒ B} {x} → f —→ g → f · x —→ g · x
  ξ-app₂ : ∀ {f : ⊢ A ⇒ B} {x y} → x —→ y → f · x —→ f · y

data _—↠_ {A} (t : ⊢ A) : ⊢ A → Set where
  done : t —↠ t
  step : ∀ {u v} → t —→ u → u —↠ v → t —↠ v

trans* : ∀ {t u v : ⊢ A} → t —↠ u → u —↠ v → t —↠ v
trans* done rs = rs
trans* (step h r) rs = step h (trans* r rs)

app₁* : ∀ {f g : ⊢ A ⇒ B} {x} → f —↠ g → f · x —↠ g · x
app₁* done = done
app₁* (step h r) = step (ξ-app₁ h) (app₁* r)

app₂* : ∀ {f : ⊢ A ⇒ B} {x y} → x —↠ y → f · x —↠ f · y
app₂* done = done
app₂* (step h r) = step (ξ-app₂ h) (app₂* r)

Irreducible : ⊢ A → Set
Irreducible t = ∀ {u} → t —→ u → ⊥

compose : ⊢ B ⇒ C → ⊢ A ⇒ B → ⊢ A ⇒ C
compose g f = s · (k · g) · f

four-I : ⊢ □ A ⇒ □ (□ A)
four-I = compose forget box-code

-- λp. K_E p (box-code (löb (forget p)))
mixed-löb : ⊢ ⊠ (□ A ⇒ A) ⇒ ⊠ A
mixed-löb = s · K E · compose box-code (compose löb forget)
