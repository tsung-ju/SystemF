module CombinedQuotation.Assemblies where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (zero; suc)
open import Data.Product using (Σ; proj₁) renaming (_,_ to _,ₚ_)
open import Data.Unit using (tt)
import Relation.Binary.PropositionalEquality as Eq
open import SystemF using (Type; ∅; ƛ_; `_; Z; _·_; step; β-ƛ; done)
open import SystemF.Assemblies public
open import SystemF.Assemblies.CartesianClosed public
open import SystemF.Applicative using (systemF)
open import SystemF.Product using (products)
import Structures
import Structures.Assemblies.Modal
import SelfInterpreter as E
import ChurchEncoding as C
import ChurchEncoding.Assemblies as Church
import CombinedQuotation as Q
import CombinedQuotation.Interactions as I
import CombinedQuotation.Realizability as R

private variable
  A : Type ∅
  X : Assembly A
private
  module Model = Structures.Assemblies.Modal systemF
  module Explicit = Model.Explicit Q.explicitQuotation
  module Interactions = Model.Interactions Q.explicitQuotation C.quotation I.conversions

open Explicit public using (⊠_; unquoteᵃ; duplicate; explicit-map)
open Explicit.Necessitation E.`id public
open Church public using (□_; implicit-map; module Löb; strong-löb→strength; module NoStrength)
open Interactions public hiding (mixed-löb; no-round-trip; no-swap-left-inverse; module Necessitation)
open Interactions.Necessitation E.`id public

module Distribution {A B} (X : Assembly A) (Y : Assembly B) where
  module H = Implication X Y
  open Explicit.Distribution X Y public using (explicit-application; explicit-K)
  open Church.Distribution X Y public using (implicit-application; implicit-K)

mixed-löb : ⊠ (□ X ⇒ᵃ X) ⟶ ⊠ X
mixed-löb {X = X} = Interactions.mixed-löb {X = X} products C.fixedPoints

-- Forgetting which value is realised recovers precisely the staged predicates.
Valid : (X : Assembly A) → R.Stages.Family A
Valid X n m = Σ (El X n) (Real X n m)

explicit-out : ∀ n {q} → Valid (⊠ X) n q → R.Stages.⊠ˢ (Valid X) n q
explicit-out n (name m x r ,ₚ h) = m ,ₚ h ,ₚ (x ,ₚ r)

explicit-in : ∀ n {q} → R.Stages.⊠ˢ (Valid X) n q → Valid (⊠ X) n q
explicit-in n (m ,ₚ h ,ₚ (x ,ₚ r)) = name m x r ,ₚ h

implicit-out : ∀ n {q} → Valid (□ X) n q → R.Stages.□ˢ (Valid X) n q
implicit-out zero (name m _ _ ,ₚ h) = m ,ₚ h ,ₚ tt
implicit-out (suc n) (name m x r ,ₚ h) = m ,ₚ h ,ₚ (x ,ₚ r)

implicit-in : ∀ n {q} → R.Stages.□ˢ (Valid X) n q → Valid (□ X) n q
implicit-in zero (m ,ₚ h ,ₚ _) = name m tt tt ,ₚ h
implicit-in (suc n) (m ,ₚ h ,ₚ (x ,ₚ r)) = name m x r ,ₚ h

module MixedReflection where
  open Model.MixedReflection (Structures.ExplicitQuotation.quotation Q.explicitQuotation) C.quotation (C.encode C.leaf) public

  -- Tracker application puts a redex in the name even for the identity.
  -- Thus implicit-map alone does not satisfy the identity law of a functor.
  no-map-identity : implicit-map (identity {X = empty}) ≃ identity → ⊥
  no-map-identity e with proj₁ (e zero (value sample))
  ... | ()

  -- Even on this canonical name, the round trip quotes an unquote redex.
  no-round-trip : defer-unquote ∘ swap-⊠□ ≃ identity {X = ⊠ (□ empty)} → ⊥
  no-round-trip = Interactions.no-round-trip {X = empty} (C.encode C.leaf) (λ ())

  no-swap-left-inverse : (back : □ (⊠ empty) ⟶ ⊠ (□ empty)) → back ∘ swap-⊠□ ≃ identity → ⊥
  no-swap-left-inverse = Interactions.no-swap-left-inverse {X = empty} m
    {q = (ƛ ` Z) · C.⌜ m ⌝} (step _ β-ƛ (done _)) (λ ())
    where m = C.encode C.leaf
