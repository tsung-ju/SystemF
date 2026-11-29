open import Structures using (Applicative; Quotation; Products)

module Structures.Assemblies.NoStrength (Λ : Applicative) (quotation : Quotation Λ) where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; 1+n≰n)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_)
open Applicative Λ
open import Structures.Assemblies Λ
import Structures.Assemblies.Modal Λ as Modal
open Modal.Implicit quotation using (□_; implicit-map)

-- At stage n, the sole value is realised by programs reaching a sample
-- of index ≥ n. Every program has an upper bound on the indices it can reach.
module Counterexample {A : Ty} (sample : ℕ → Tm A) (bound : Tm A → ℕ)
  (bounded : ∀ {m k} → m —↠ sample k → k ≤ bound m) where

  X : Assembly A
  Family.fiber (family X) n = Eq.setoid ⊤
  Family.restrict (family X) n x = tt
  Family.restrict-cong (family X) n e = Eq.refl
  Family.Real (family X) n m x = Σ ℕ λ k → (n ≤ k) × (m —↠ sample k)
  Family.real-cong (family X) n e r = r
  Family.expand (family X) n h (k , lower , r) = k , lower , trans h r
  Family.down (family X) n (k , lower , r) = k , ≤-trans (n≤1+n n) lower , r
  cover X n x = sample n , n , ≤-refl , done

  no-strength : (X ⟶ □ X) → ⊥
  no-strength f = impossible (at (suc (bound (code zero))))
    where
      code : ℕ → Tm A
      code n = term (map f n tt)

      -- Restriction of a boxed value preserves its program name exactly.
      fixed : ∀ n → code n ≡ code zero
      fixed zero = Eq.refl
      fixed (suc n) = Eq.trans (proj₁ (natural f n tt)) (fixed n)

      at : ∀ n → Real X n (code zero) tt
      at n = Eq.subst (λ m → Real X n m tt) (fixed (suc n)) (witness (map f (suc n) tt))

      impossible : Real X (suc (bound (code zero))) (code zero) tt → ⊥
      impossible (k , lower , h) = 1+n≰n (≤-trans lower (bounded h))

  module Strong (products : Products Λ) where
    open import Structures.Assemblies.CartesianClosed Λ products
    open StrongLöb □_ implicit-map

    -- This single instance of the strong Löb schema already fails.
    no-strong-löb : ((□ (X ×ᵃ □ X) ⇒ᵃ (X ×ᵃ □ X)) ⟶ (X ×ᵃ □ X)) → ⊥
    no-strong-löb strong = no-strength (strong-löb→strength X strong)
