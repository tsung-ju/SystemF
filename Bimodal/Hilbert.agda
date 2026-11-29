module Bimodal.Hilbert where

open import Bimodal.Formula public
open import Data.Empty using (⊥)

private variable A B C : Ty

-- The type parameters belong to the literal syntax of a primitive.
data Primitive : Ty → Set where
  const : Primitive (A ⇒ B ⇒ A)
  distribute : Primitive ((A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C)
  one : Primitive ⊤
  pair′ : Primitive (A ⇒ B ⇒ A × B)
  first : Primitive (A × B ⇒ A)
  second : Primitive (A × B ⇒ B)
  modal-K : (q : Mode) → Primitive (Box q (A ⇒ B) ⇒ Box q A ⇒ Box q B)
  evaluate : Primitive (⊠ A ⇒ A)
  duplicate : Primitive (⊠ A ⇒ ⊠ (⊠ A))
  -- igfix produces a name when given the name of a program.
  lob : Primitive (□ (□ A ⇒ A) ⇒ □ A)
  forget′ : Primitive (⊠ A ⇒ □ A)
  box-code′ : Primitive (□ A ⇒ ⊠ (□ A))
  code-box′ : Primitive (□ A ⇒ □ (⊠ A))

-- Derivations are closed. Necessitation quotes the particular derivation.
infix 3 ⊢_
infixl 8 _·_
data ⊢_ : Ty → Set where
  prim : Primitive A → ⊢ A
  _·_ : ⊢ A ⇒ B → ⊢ A → ⊢ B
  nec : (q : Mode) → ⊢ A → ⊢ Box q A
  -- gfix runs a closed program on the name of its own fixed point.
  fix : (⊢ □ A ⇒ A) → ⊢ A

pattern k {A} {B} = prim (const {A} {B})
pattern s {A} {B} {C} = prim (distribute {A} {B} {C})
pattern unit = prim one
pattern pair {A} {B} = prim (pair′ {A} {B})
pattern fst {A} {B} = prim (first {A} {B})
pattern snd {A} {B} = prim (second {A} {B})
pattern K {A} {B} q = prim (modal-K {A} {B} q)
pattern eval {A} = prim (evaluate {A})
pattern four-E {A} = prim (duplicate {A})
pattern löb {A} = prim (lob {A})
pattern forget {A} = prim (forget′ {A})
pattern box-code {A} = prim (box-code′ {A})
pattern code-box {A} = prim (code-box′ {A})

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

-- Conversion is a finite zigzag of the reduction rules above.
infix 3 _≈_
data _≈_ {A} : ⊢ A → ⊢ A → Set where
  same : ∀ {t} → t ≈ t
  forward : ∀ {t u v} → t —→ u → u ≈ v → t ≈ v
  backward : ∀ {t u v} → u —→ t → u ≈ v → t ≈ v

id : ⊢ A ⇒ A
id {A} = s · k · k {B = A}

compose : ⊢ B ⇒ C → ⊢ A ⇒ B → ⊢ A ⇒ C
compose g f = s · (k · g) · f

four-I : ⊢ □ A ⇒ □ (□ A)
four-I = compose forget box-code

-- λp. K_E p (box-code (löb (forget p)))
mixed-löb : ⊢ ⊠ (□ A ⇒ A) ⇒ ⊠ A
mixed-löb = s · K E · compose box-code (compose löb forget)
