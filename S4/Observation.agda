module S4.Observation where

open import S4.Logic
open import S4.SystemF using (Types; module Target)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Unit.Base as U
import SystemF as F
import SelfInterpreter as BP

private variable A B C : Formula

-- The evaluator carries a proof together with its value at each box.
-- Application builds a new payload and T runs the one in its argument.
Value : Formula → Set
Value (atom _) = U.⊤
Value ⊤ = U.⊤
Value (A ⇒ B) = Value A → Value B
Value (A ∧ B) = Value A × Value B
Value (□ A) = (⊢ A) × Value A

eval : ⊢ A → Value A
eval k x _ = x
eval s f g x = f x (g x)
eval unit = U.tt
eval pair = _,_
eval fst = proj₁
eval snd = proj₂
eval K (f , a) (x , b) = (f · x) , a b
eval T = proj₂
eval four (x , a) = nec x , (x , a)
eval (nec t) = t , eval t
eval (f · x) = eval f (eval x)

observe : Types → ⊢ □ ⊤ → F.Closed BP.`Id
observe types t = Target.compile types (proj₁ (eval t))

-- The hole is outside necessitation. Closed arguments and functions in
-- the surrounding context may use every S4 rule, including necessitation.
data Context : Formula → Formula → Set where
  hole : Context A A
  left : Context A (B ⇒ C) → ⊢ B → Context A C
  right : ⊢ B ⇒ C → Context A B → Context A C

plug : Context A B → ⊢ A → ⊢ B
plug hole t = t
plug (left c x) t = plug c t · x
plug (right f c) t = f · plug c t

Substitution = ℕ → Formula

instantiate : Substitution → Formula → Formula
instantiate σ (atom p) = σ p
instantiate σ ⊤ = ⊤
instantiate σ (A ⇒ B) = instantiate σ A ⇒ instantiate σ B
instantiate σ (A ∧ B) = instantiate σ A ∧ instantiate σ B
instantiate σ (□ A) = □ instantiate σ A

instance-of : (σ : Substitution) → ⊢ A → ⊢ instantiate σ A
instance-of σ k = k
instance-of σ s = s
instance-of σ unit = unit
instance-of σ pair = pair
instance-of σ fst = fst
instance-of σ snd = snd
instance-of σ K = K
instance-of σ T = T
instance-of σ four = four
instance-of σ (nec t) = nec (instance-of σ t)
instance-of σ (f · x) = instance-of σ f · instance-of σ x
