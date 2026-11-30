module S4.Hilbert.Logic where

open import S4.Formula public

private variable A B C : Formula

-- The constructive necessity fragment, presented as closed Hilbert proofs.
infix 3 ⊢_
infixl 8 _·_
data ⊢_ : Formula → Set where
  k : ⊢ A ⇒ B ⇒ A
  s : ⊢ (A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C
  unit : ⊢ ⊤
  pair : ⊢ A ⇒ B ⇒ A ∧ B
  fst : ⊢ A ∧ B ⇒ A
  snd : ⊢ A ∧ B ⇒ B
  K : ⊢ □ (A ⇒ B) ⇒ □ A ⇒ □ B
  T : ⊢ □ A ⇒ A
  four : ⊢ □ A ⇒ □ (□ A)
  nec : ⊢ A → ⊢ □ A
  _·_ : ⊢ A ⇒ B → ⊢ A → ⊢ B

id : ⊢ A ⇒ A
id {A} = s · k · k {B = A}
