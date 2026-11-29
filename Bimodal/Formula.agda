module Bimodal.Formula where

open import Data.Nat.Base using (ℕ)

data Mode : Set where E I : Mode

infixr 6 _⇒_
infixr 7 _×_
data Ty : Set where
  atom : ℕ → Ty
  ⊤ : Ty
  _⇒_ _×_ : Ty → Ty → Ty
  Box : Mode → Ty → Ty

⊠_ □_ : Ty → Ty
⊠_ = Box E
□_ = Box I
