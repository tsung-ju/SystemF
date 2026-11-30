module S4.DualContext where

open import S4.DualContext.Syntax public hiding (module SubstitutionLaws)
open import S4.DualContext.SystemF public using (Types; module Target)
open import S4.Assemblies public using (Assembly; _⟶_; _⇒ᵃ_; □ᵃ; _⊩_)
open import S4.DualContext.Assemblies public using (module Model; module Computation)
open import S4.DualContext.Observation public using (evaluate-box; observe)
import S4.DualContext.Adequacy

module Adequacy = S4.DualContext.Adequacy
