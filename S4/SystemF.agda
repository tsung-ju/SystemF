module S4.SystemF where

open import S4.Logic
import SystemF as F
import SystemF.Product as Product
import SelfInterpreter as BP
open import SystemF.Applicative using (systemF)
open import Structures using (Applicative)
private module App = Applicative systemF
open import Data.Nat.Base using (ℕ)

Types = ℕ → F.Type F.∅

module Target (types : Types) where
  ty : Formula → F.Type F.∅
  ty (atom p) = types p
  ty ⊤ = BP.`Id
  ty (A ⇒ B) = ty A F.⇒ ty B
  ty (A ∧ B) = ty A Product.× ty B
  ty (□ A) = BP.□ ty A

  compile : ∀ {A} → ⊢ A → F.Closed (ty A)
  compile k = App.const
  compile s = App.subst
  compile unit = BP.`id
  compile pair = Product.pack
  compile fst = Product.fst
  compile snd = Product.snd
  compile K = BP.`K
  compile T = BP.`unquote
  compile four = BP.`4
  compile (nec d) = BP.`quote (compile d)
  compile (f · x) = compile f F.· compile x
