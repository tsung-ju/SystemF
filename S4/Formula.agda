module S4.Formula where

open import Data.Nat.Base using (ℕ)

infixr 6 _⇒_
infixr 7 _∧_
infix 8 □_
data Formula : Set where
  atom : ℕ → Formula
  ⊤ : Formula
  _⇒_ _∧_ : Formula → Formula → Formula
  □_ : Formula → Formula

module Instantiation where
  Substitution = ℕ → Formula

  instantiate : Substitution → Formula → Formula
  instantiate σ (atom p) = σ p
  instantiate σ ⊤ = ⊤
  instantiate σ (A ⇒ B) = instantiate σ A ⇒ instantiate σ B
  instantiate σ (A ∧ B) = instantiate σ A ∧ instantiate σ B
  instantiate σ (□ A) = □ instantiate σ A
