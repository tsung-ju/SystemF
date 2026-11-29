module ChurchEncoding.Assemblies where

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (n≤1+n; ≤-trans; ≤-refl)
open import Data.Product using () renaming (_,_ to _,ₚ_)
open import SystemF using (_—↠_)
open import SystemF.Applicative using (systemF)
open import SystemF.Product using (products)
open import SystemF.Assemblies.CartesianClosed
import Structures.Assemblies.Modal
import Structures.Assemblies.NoStrength
import ChurchEncoding as C
import ChurchEncoding.NoEval as NoEval

private module Implicit = Structures.Assemblies.Modal.Implicit systemF C.quotation
open Implicit public using (□_; implicit-map; module Distribution)
module Löb = Implicit.Löb C.fixedPoints
open StrongLöb □_ implicit-map public

module NoStrength where
  private
    open NoEval.NormalInputs using (example)
    open NoEval.TypeArguments using (limit; within-limit; preserve*; count-arrows)

    -- The type argument in example k has a binder with k + 1 occurrences.
    -- Every reduct of m respects the bound on binder occurrences in m.
    bounded : ∀ {m k} → m —↠ example k → k ≤ limit m
    bounded {m} {k} h with preserve* h (within-limit m ≤-refl)
    ... | _ ,ₚ count ,ₚ _ rewrite count-arrows k = ≤-trans (n≤1+n k) count

    module Test = Structures.Assemblies.NoStrength.Counterexample systemF C.quotation example limit bounded

  open Test public using (no-strength) renaming (X to counterexample)

  open Test.Strong products public using (no-strong-löb)
