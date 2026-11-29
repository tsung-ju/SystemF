module Bimodal.Hilbert.Instantiation where

open import Bimodal.Hilbert
open import Data.Nat.Base using (ℕ)

Substitution = ℕ → Ty

instantiate : Substitution → Ty → Ty
instantiate σ (atom n) = σ n
instantiate σ ⊤ = ⊤
instantiate σ (A ⇒ B) = instantiate σ A ⇒ instantiate σ B
instantiate σ (A × B) = instantiate σ A × instantiate σ B
instantiate σ (Box q A) = Box q (instantiate σ A)

private
  inst-primitive : ∀ σ {A} → Primitive A → Primitive (instantiate σ A)
  inst-primitive σ const = const
  inst-primitive σ distribute = distribute
  inst-primitive σ one = one
  inst-primitive σ pair′ = pair′
  inst-primitive σ first = first
  inst-primitive σ second = second
  inst-primitive σ (modal-K q) = modal-K q
  inst-primitive σ evaluate = evaluate
  inst-primitive σ duplicate = duplicate
  inst-primitive σ lob = lob
  inst-primitive σ forget′ = forget′
  inst-primitive σ box-code′ = box-code′
  inst-primitive σ code-box′ = code-box′

instance-of : ∀ σ {A} → ⊢ A → ⊢ instantiate σ A
instance-of σ (prim c) = prim (inst-primitive σ c)
instance-of σ (f · x) = instance-of σ f · instance-of σ x
instance-of σ (nec q x) = nec q (instance-of σ x)
instance-of σ (fix f) = fix (instance-of σ f)
