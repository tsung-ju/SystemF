module S4.DualContext.Observation where

open import S4.DualContext.Syntax renaming (_,_ to _,ᶜ_)
open SubstitutionLaws
open import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star using ( _◅_; _◅◅_; gmap)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Unit.Base as Unit
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; sym)

private variable
  A B : Formula
  Δ Γ : Ctx

private
  -- At a box we return both the literal payload reached by reduction and
  -- the evidence needed to run it later in a letbox body.
  Reducible : (A : Formula) → Closed A → Set
  Reducible (atom _) t = Unit.⊤
  Reducible ⊤ t = Unit.⊤
  Reducible (A ⇒ B) f = ∀ x → Reducible A x → Reducible B (f · x)
  Reducible (A ∧ B) t = Reducible A (fst t) × Reducible B (snd t)
  Reducible (□ A) t = Σ (Closed A) λ p → (t —↠ box p) × Reducible A p

  expand : (A : Formula) {t u : Closed A} → t —↠ u → Reducible A u → Reducible A t
  expand (atom _) r h = Unit.tt
  expand ⊤ r h = Unit.tt
  expand (A ⇒ B) r h x rx = expand B (gmap (_· x) ξ-app₁ r) (h x rx)
  expand (A ∧ B) r (h , j) = expand A (gmap fst ξ-fst r) h , expand B (gmap snd ξ-snd r) j
  expand (□ A) r (p , s , rp) = p , r ◅◅ s , rp

  fundamental : (t : Δ ؛ Γ ⊢ A) (μ : Env Δ Closed) (γ : Env Γ Closed) →
    (∀ {B} (u : Δ ∋ B) → Reducible B (μ u)) → (∀ {B} (x : Γ ∋ B) → Reducible B (γ x)) →
    Reducible A (subst μ γ t)
  fundamental (var x) μ γ m v = v x
  fundamental {A = A} (mvar u) μ γ m v = Eq.subst (Reducible A) (sym (rename-closed (μ u))) (m u)
  fundamental unit μ γ m v = Unit.tt
  fundamental (pair {A = A} {B} t u) μ γ m v =
    expand A (β-fst ◅ Star.ε) (fundamental t μ γ m v) , expand B (β-snd ◅ Star.ε) (fundamental u μ γ m v)
  fundamental (fst t) μ γ m v = proj₁ (fundamental t μ γ m v)
  fundamental (snd t) μ γ m v = proj₂ (fundamental t μ γ m v)
  fundamental (f · x) μ γ m v = fundamental f μ γ m v _ (fundamental x μ γ m v)
  fundamental (lam {B = B} t) μ γ m v x rx = expand B (β-lam ◅ Star.ε)
    (Eq.subst (Reducible B) (sym body) (fundamental t μ (extend γ x) m (λ { Z → rx ; (S y) → v y })))
    where
      body = compose-subst mvar (extend var x) μ _ μ (extend γ x)
        (λ u → subst-id mvar (λ ()) (λ ()) (λ ()) (μ u))
        (λ { Z → refl ; (S y) → close-weaken (λ z → z) S_ mvar (extend var x) (γ y) }) t
  fundamental (box t) μ γ m v = subst μ (λ ()) t , Star.ε , fundamental t μ (λ ()) m (λ ())
  -- First expose q's box, then splice its untouched payload into t by modal β.
  fundamental (letbox {B = B} q t) μ γ m v with fundamental q μ γ m v
  ... | p , steps , rp = expand B (gmap (λ q′ → letbox q′ (subst names vars t)) ξ-let₁ steps ◅◅ (β-box ◅ Star.ε))
    (Eq.subst (Reducible B) (sym body) (fundamental t (extend μ p) γ (λ { Z → rp ; (S u) → m u }) v))
    where
      names = extend (λ u → rename S_ (λ ()) (μ u)) (mvar Z)
      vars = λ {T} (x : _ ∋ T) → rename S_ (λ y → y) (γ x)
      body = compose-subst (extend mvar p) var names vars (extend μ p) γ
        (λ { Z → rename-closed p ; (S u) → close-weaken {Γ = ε} S_ (λ ()) (extend mvar p) (λ ()) (μ u) })
        (λ x → close-weaken S_ (λ y → y) (extend mvar p) var (γ x)) t

-- The observer runs the source small-step calculus up to its outer box.
evaluate-box : (t : Closed (□ A)) → Σ (Closed A) λ p → t —↠ box p
evaluate-box {A} t with Eq.subst (Reducible (□ A)) (subst-id (λ ()) (λ ()) (λ ()) (λ ()) t)
  (fundamental t (λ ()) (λ ()) (λ ()) (λ ()))
... | p , r , _ = p , r

observe : Closed (□ A) → Closed A
observe t = proj₁ (evaluate-box t)
