module S4.SystemF where

open import S4.Formula
import SystemF as F
import SystemF.Product as Product
import SelfInterpreter as BP
open import Data.Nat.Base using (ℕ)

Types = ℕ → F.Type F.∅

module Target (types : Types) where
  ty : Formula → F.Type F.∅
  ty (atom p) = types p
  ty ⊤ = BP.`Id
  ty (A ⇒ B) = ty A F.⇒ ty B
  ty (A ∧ B) = ty A Product.× ty B
  ty (□ A) = BP.□ ty A
