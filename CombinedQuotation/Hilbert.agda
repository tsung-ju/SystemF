module CombinedQuotation.Hilbert where

open import CombinedQuotation.Hilbert.Model public hiding (module Interpretation)
import CombinedQuotation.Hilbert.Model as Model
open import CombinedQuotation.Hilbert.Compiler using (module Emit)
open import Data.Nat.Base using (ℕ)

module Interpretation (atoms : ℕ → Object) where
  open Model.Interpretation atoms public renaming
    (compile to literal; compile-step to literal-step; compile-steps to literal-steps)
  open Emit atoms public
