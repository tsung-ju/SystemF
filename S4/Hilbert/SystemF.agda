module S4.Hilbert.SystemF where

open import S4.Hilbert.Logic
import S4.SystemF as Base
open Base public using (Types)
import SystemF as F
import SystemF.Product as Product
import SelfInterpreter as BP
open import SystemF.Applicative using (systemF)
open import Structures using (Applicative)
private module App = Applicative systemF

module Target (types : Types) where
  open Base.Target types public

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
