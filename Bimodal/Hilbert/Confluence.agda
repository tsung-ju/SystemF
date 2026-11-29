module Bimodal.Hilbert.Confluence where

open import Bimodal.Hilbert
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_) renaming (_×_ to _×ₚ_)
import Data.Unit.Base as U
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

private variable A B C : Ty

irreducible-reduct : ∀ {t u : ⊢ A} → Irreducible t → t —↠ u → t ≡ u
irreducible-reduct _ done = refl
irreducible-reduct stuck (step h _) = ⊥-elim (stuck h)

private
  infix 3 _↝_ _⇛_

  -- The modal rules and fix have no active subterm competing with the head step.
  data _↝_ : ∀ {A} → ⊢ A → ⊢ A → Set where
    h-K : ∀ {q} {f : ⊢ A ⇒ B} {x} → K q · nec q f · nec q x ↝ nec q (f · x)
    h-eval : ∀ {x : ⊢ A} → eval · nec E x ↝ x
    h-four : ∀ {x : ⊢ A} → four-E · nec E x ↝ nec E (nec E x)
    h-forget : ∀ {x : ⊢ A} → forget · nec E x ↝ nec I x
    h-box : ∀ {x : ⊢ A} → box-code · nec I x ↝ nec E (nec I x)
    h-code : ∀ {x : ⊢ A} → code-box · nec I x ↝ nec I (nec E x)
    h-löb : ∀ {f : ⊢ □ A ⇒ A} → löb · nec I f ↝ nec I (fix f)
    h-fix : ∀ {f : ⊢ □ A ⇒ A} → fix f ↝ f · nec I (fix f)

  head-step : ∀ {t u : ⊢ A} → t ↝ u → t —→ u
  head-step h-K = β-K
  head-step h-eval = β-eval
  head-step h-four = β-four-E
  head-step h-forget = β-forget
  head-step h-box = β-box-code
  head-step h-code = β-code-box
  head-step h-löb = β-löb
  head-step h-fix = β-fix

  unambiguous : ∀ {t u v : ⊢ A} → t ↝ u → t ↝ v → u ≡ v
  unambiguous h-K h-K = refl
  unambiguous h-eval h-eval = refl
  unambiguous h-four h-four = refl
  unambiguous h-forget h-forget = refl
  unambiguous h-box h-box = refl
  unambiguous h-code h-code = refl
  unambiguous h-löb h-löb = refl
  unambiguous h-fix h-fix = refl

  operands : ∀ {f : ⊢ A ⇒ B} {x y} → (f · x) ↝ y → Irreducible f ×ₚ Irreducible x
  operands h-K = (λ { (ξ-app₁ ()) ; (ξ-app₂ ()) }) , (λ ())
  operands h-eval = (λ ()) , (λ ())
  operands h-four = (λ ()) , (λ ())
  operands h-forget = (λ ()) , (λ ())
  operands h-box = (λ ()) , (λ ())
  operands h-code = (λ ()) , (λ ())
  operands h-löb = (λ ()) , (λ ())

  Leaf : ⊢ A → Set
  Leaf (_ · _) = ⊥
  Leaf _ = U.⊤

  -- Parallel contraction reduces both residual copies of an argument to s.
  data _⇛_ : ∀ {A} → ⊢ A → ⊢ A → Set where
    leaf : ∀ {t : ⊢ A} → Leaf t → t ⇛ t
    app : ∀ {f g : ⊢ A ⇒ B} {x y} → f ⇛ g → x ⇛ y → f · x ⇛ g · y
    head : ∀ {t u : ⊢ A} → t ↝ u → t ⇛ u
    pk : ∀ {x u : ⊢ A} {y : ⊢ B} → x ⇛ u → k · x · y ⇛ u
    ps : ∀ {f f′ : ⊢ A ⇒ B ⇒ C} {g g′ x x′} → f ⇛ f′ → g ⇛ g′ → x ⇛ x′
      → s · f · g · x ⇛ f′ · x′ · (g′ · x′)
    p₁ : ∀ {x u : ⊢ A} {y : ⊢ B} → x ⇛ u → fst · (pair · x · y) ⇛ u
    p₂ : ∀ {x : ⊢ A} {y v : ⊢ B} → y ⇛ v → snd · (pair · x · y) ⇛ v

  stationary : (t : ⊢ A) → t ⇛ t
  stationary (f · x) = app (stationary f) (stationary x)
  stationary k = leaf U.tt
  stationary s = leaf U.tt
  stationary unit = leaf U.tt
  stationary pair = leaf U.tt
  stationary fst = leaf U.tt
  stationary snd = leaf U.tt
  stationary (K _) = leaf U.tt
  stationary eval = leaf U.tt
  stationary four-E = leaf U.tt
  stationary löb = leaf U.tt
  stationary forget = leaf U.tt
  stationary box-code = leaf U.tt
  stationary code-box = leaf U.tt
  stationary (nec _ _) = leaf U.tt
  stationary (fix _) = leaf U.tt

  serialize : ∀ {t u : ⊢ A} → t ⇛ u → t —↠ u
  serialize (leaf _) = done
  serialize (app f x) = trans* (app₁* (serialize f)) (app₂* (serialize x))
  serialize (head h) = step (head-step h) done
  serialize (pk x) = step β-k (serialize x)
  serialize (ps f g x) = trans* (app₁* (app₁* (app₂* (serialize f))))
    (trans* (app₁* (app₂* (serialize g))) (trans* (app₂* (serialize x)) (step β-s done)))
  serialize (p₁ x) = step β-fst (serialize x)
  serialize (p₂ y) = step β-snd (serialize y)

  parallel : ∀ {t u : ⊢ A} → t —→ u → t ⇛ u
  parallel β-k = pk (stationary _)
  parallel β-s = ps (stationary _) (stationary _) (stationary _)
  parallel β-fst = p₁ (stationary _)
  parallel β-snd = p₂ (stationary _)
  parallel β-K = head h-K
  parallel β-eval = head h-eval
  parallel β-four-E = head h-four
  parallel β-forget = head h-forget
  parallel β-box-code = head h-box
  parallel β-code-box = head h-code
  parallel β-löb = head h-löb
  parallel β-fix = head h-fix
  parallel (ξ-app₁ h) = app (parallel h) (stationary _)
  parallel (ξ-app₂ h) = app (stationary _) (parallel h)

  Join : ⊢ A → ⊢ A → Set
  Join u v = Σ _ λ w → (u ⇛ w) ×ₚ (v ⇛ w)

  swap : ∀ {u v : ⊢ A} → Join u v → Join v u
  swap (w , r , l) = w , l , r

  head-app : ∀ {f g : ⊢ A ⇒ B} {x y v} → (f · x) ↝ v → f ⇛ g → x ⇛ y → Join v (g · y)
  head-app h f x with operands h
  ... | l , r with irreducible-reduct l (serialize f) | irreducible-reduct r (serialize x)
  ...   | refl | refl = _ , stationary _ , head h

  diamond : ∀ {t u v : ⊢ A} → t ⇛ u → t ⇛ v → Join u v
  diamond (leaf _) r = _ , r , stationary _
  diamond l (leaf _) = _ , stationary _ , l
  diamond (app f x) (app g y) with diamond f g | diamond x y
  ... | _ , a , b | _ , c , d = _ , app a c , app b d
  diamond (head h) (head j) with unambiguous h j
  ... | refl = _ , stationary _ , stationary _
  diamond (head h) (app f x) = head-app h f x
  diamond (app f x) (head h) = swap (head-app h f x)
  diamond (pk p) (pk q) = diamond p q
  diamond (p₁ p) (p₁ q) = diamond p q
  diamond (p₂ p) (p₂ q) = diamond p q
  diamond (ps f g x) (ps f′ g′ x′) with diamond f f′ | diamond g g′ | diamond x x′
  ... | _ , a , b | _ , c , d | _ , e , j = _ , app (app a e) (app c e) , app (app b j) (app d j)
  diamond (pk p) (app (app (leaf _) q) _) with diamond p q
  ... | _ , a , b = _ , a , pk b
  diamond (app (app (leaf _) q) _) (pk p) with diamond q p
  ... | _ , a , b = _ , pk a , b
  diamond (p₁ p) (app (leaf _) (app (app (leaf _) q) _)) with diamond p q
  ... | _ , a , b = _ , a , p₁ b
  diamond (app (leaf _) (app (app (leaf _) q) _)) (p₁ p) with diamond q p
  ... | _ , a , b = _ , p₁ a , b
  diamond (p₂ p) (app (leaf _) (app (app (leaf _) _) q)) with diamond p q
  ... | _ , a , b = _ , a , p₂ b
  diamond (app (leaf _) (app (app (leaf _) _) q)) (p₂ p) with diamond q p
  ... | _ , a , b = _ , p₂ a , b
  diamond (ps f g x) (app (app (app (leaf _) f′) g′) x′) with diamond f f′ | diamond g g′ | diamond x x′
  ... | _ , a , b | _ , c , d | _ , e , j = _ , app (app a e) (app c e) , ps b d j
  diamond (app (app (app (leaf _) f) g) x) (ps f′ g′ x′) with diamond f f′ | diamond g g′ | diamond x x′
  ... | _ , a , b | _ , c , d | _ , e , j = _ , ps a c e , app (app b j) (app d j)

  strip : ∀ {t u v : ⊢ A} → t ⇛ u → t —↠ v → Σ _ λ w → (u —↠ w) ×ₚ (v ⇛ w)
  strip p done = _ , done , p
  strip p (step h r) with diamond p (parallel h)
  ... | _ , l , m with strip m r
  ...   | w , n , k′ = w , trans* (serialize l) n , k′

confluence : ∀ {t u v : ⊢ A} → t —↠ u → t —↠ v → Σ _ λ w → (u —↠ w) ×ₚ (v —↠ w)
confluence done r = _ , r , done
confluence (step h l) r with strip (parallel h) r
... | _ , m , n with confluence l m
...   | w , a , b = w , a , trans* (serialize n) b

unique-normal-form : ∀ {t u v : ⊢ A} → t —↠ u → t —↠ v → Irreducible u → Irreducible v → u ≡ v
unique-normal-form l r nu nv with confluence l r
... | _ , a , b = trans (irreducible-reduct nu a) (sym (irreducible-reduct nv b))

church-rosser : ∀ {t u : ⊢ A} → t ≈ u → Σ _ λ w → (t —↠ w) ×ₚ (u —↠ w)
church-rosser same = _ , done , done
church-rosser (forward h e) with church-rosser e
... | w , l , r = w , step h l , r
church-rosser (backward h e) with church-rosser e
... | _ , l , r with confluence (step h done) l
...   | w , a , b = w , a , trans* r b

convertible-irreducibles : ∀ {t u : ⊢ A} → t ≈ u → Irreducible t → Irreducible u → t ≡ u
convertible-irreducibles e nt nu with church-rosser e
... | _ , l , r = trans (irreducible-reduct nt l) (sym (irreducible-reduct nu r))
