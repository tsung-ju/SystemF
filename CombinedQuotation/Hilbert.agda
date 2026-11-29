module CombinedQuotation.Hilbert where

import Bimodal.Hilbert as H
import Bimodal.Hilbert.Assemblies as Models
import CombinedQuotation as Q
import ChurchEncoding as I
import CombinedQuotation.Interactions as Mix
import SelfInterpreter as S
open import Relation.Binary.PropositionalEquality using (sym)
open import SystemF.Applicative using (systemF)
open import SystemF.Product using (products)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (zero)
open import Data.Product using (proj₁)
open import Data.Unit.Base using (tt)

open Models systemF products Q.explicitQuotation I.quotation Mix.conversions I.fixedPoints S.`id public

-- At the terminal assembly every proof has the same value. Necessitation
-- retains the chosen System F program even when the values agree.
module HilbertQuotation where
  module Sem = Interpretation (λ _ → One)
  open Sem.Asm using (_≃_)

  literal computed : H.⊢ H.⊤
  literal = H.unit
  computed = H.k H.· H.unit H.· H.unit

  same-value : Sem.denote literal ≃ Sem.denote computed
  same-value n x = sym (Sem.section-step {p = computed} H.β-k n x)

  distinct-names : ∀ q → Sem.denote (H.nec q literal) ≃ Sem.denote (H.nec q computed) → ⊥
  distinct-names H.E equal with proj₁ (equal zero tt)
  ... | ()
  distinct-names H.I equal with proj₁ (equal zero tt)
  ... | ()
