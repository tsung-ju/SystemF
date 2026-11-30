module S4.DualContext.Syntax where

open import S4.Formula public
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)

infixl 5 _,_
data Ctx : Set where
  ε : Ctx
  _,_ : Ctx → Formula → Ctx

private variable
  Δ Δ′ Γ Γ′ Ξ : Ctx
  A B C : Formula

infix 4 _∋_
data _∋_ : Ctx → Formula → Set where
  Z : Γ , A ∋ A
  S_ : Γ ∋ A → Γ , B ∋ A

-- Δ contains modal variables and Γ contains ordinary variables. A box resets Γ.
infix 3 _؛_⊢_
infixl 8 _·_
data _؛_⊢_ (Δ Γ : Ctx) : Formula → Set where
  var : Γ ∋ A → Δ ؛ Γ ⊢ A
  mvar : Δ ∋ A → Δ ؛ Γ ⊢ A
  unit : Δ ؛ Γ ⊢ ⊤
  pair : Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ B → Δ ؛ Γ ⊢ A ∧ B
  fst : Δ ؛ Γ ⊢ A ∧ B → Δ ؛ Γ ⊢ A
  snd : Δ ؛ Γ ⊢ A ∧ B → Δ ؛ Γ ⊢ B
  lam : Δ ؛ Γ , A ⊢ B → Δ ؛ Γ ⊢ A ⇒ B
  _·_ : Δ ؛ Γ ⊢ A ⇒ B → Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ B
  box : Δ ؛ ε ⊢ A → Δ ؛ Γ ⊢ □ A
  letbox : Δ ؛ Γ ⊢ □ A → Δ , A ؛ Γ ⊢ B → Δ ؛ Γ ⊢ B

Closed : Formula → Set
Closed A = ε ؛ ε ⊢ A

Env : Ctx → (Formula → Set) → Set
Env Γ F = ∀ {A} → Γ ∋ A → F A

empty : ∀ {F} → Env ε F
empty ()

extend : ∀ {F} → Env Γ F → F A → Env (Γ , A) F
extend ρ a Z = a
extend ρ a (S x) = ρ x

Ren : Ctx → Ctx → Set
Ren Γ Γ′ = Env Γ (Γ′ ∋_)

lift : Ren Γ Γ′ → Ren (Γ , A) (Γ′ , A)
lift ρ = extend (λ x → S (ρ x)) Z

rename : Ren Δ Δ′ → Ren Γ Γ′ → Δ ؛ Γ ⊢ A → Δ′ ؛ Γ′ ⊢ A
rename μ ρ (var x) = var (ρ x)
rename μ ρ (mvar u) = mvar (μ u)
rename μ ρ unit = unit
rename μ ρ (pair t u) = pair (rename μ ρ t) (rename μ ρ u)
rename μ ρ (fst t) = fst (rename μ ρ t)
rename μ ρ (snd t) = snd (rename μ ρ t)
rename μ ρ (lam t) = lam (rename μ (lift ρ) t)
rename μ ρ (f · x) = rename μ ρ f · rename μ ρ x
rename μ ρ (box t) = box (rename μ (λ ()) t)
rename μ ρ (letbox p t) = letbox (rename μ ρ p) (rename (lift μ) ρ t)

subst : Env Δ (Δ′ ؛ ε ⊢_) → Env Γ (Δ′ ؛ Γ′ ⊢_) → Δ ؛ Γ ⊢ A → Δ′ ؛ Γ′ ⊢ A
subst μ ρ (var x) = ρ x
subst μ ρ (mvar u) = rename (λ x → x) (λ ()) (μ u)
subst μ ρ unit = unit
subst μ ρ (pair t u) = pair (subst μ ρ t) (subst μ ρ u)
subst μ ρ (fst t) = fst (subst μ ρ t)
subst μ ρ (snd t) = snd (subst μ ρ t)
subst μ ρ (lam t) = lam (subst μ (extend (λ x → rename (λ y → y) S_ (ρ x)) (var Z)) t)
subst μ ρ (f · x) = subst μ ρ f · subst μ ρ x
subst μ ρ (box t) = box (subst μ (λ ()) t)
subst μ ρ (letbox p t) = letbox (subst μ ρ p)
  (subst (extend (λ u → rename S_ (λ ()) (μ u)) (mvar Z)) (λ x → rename S_ (λ y → y) (ρ x)) t)

-- let box u = box p in t --> t[p/u], including occurrences beneath box.
-- Runtime congruence descends into lambda and both parts of letbox. Box
-- bodies keep their literal syntax, so there is no congruence under box.
infix 3 _—→_
data _—→_ : Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ A → Set where
  β-lam : {t : Δ ؛ Γ , A ⊢ B} {u : Δ ؛ Γ ⊢ A} → lam t · u —→ subst mvar (extend var u) t
  β-box : {p : Δ ؛ ε ⊢ A} {t : Δ , A ؛ Γ ⊢ B} → letbox (box p) t —→ subst (extend mvar p) var t
  β-fst : {t : Δ ؛ Γ ⊢ A} {u : Δ ؛ Γ ⊢ B} → fst (pair t u) —→ t
  β-snd : {t : Δ ؛ Γ ⊢ A} {u : Δ ؛ Γ ⊢ B} → snd (pair t u) —→ u
  ξ-lam : {t u : Δ ؛ Γ , A ⊢ B} → t —→ u → lam t —→ lam u
  ξ-app₁ : {f g : Δ ؛ Γ ⊢ A ⇒ B} {x : Δ ؛ Γ ⊢ A} → f —→ g → f · x —→ g · x
  ξ-app₂ : {f : Δ ؛ Γ ⊢ A ⇒ B} {x y : Δ ؛ Γ ⊢ A} → x —→ y → f · x —→ f · y
  ξ-pair₁ : {x y : Δ ؛ Γ ⊢ A} {z : Δ ؛ Γ ⊢ B} → x —→ y → pair x z —→ pair y z
  ξ-pair₂ : {z : Δ ؛ Γ ⊢ A} {x y : Δ ؛ Γ ⊢ B} → x —→ y → pair z x —→ pair z y
  ξ-fst : {x y : Δ ؛ Γ ⊢ A ∧ B} → x —→ y → fst x —→ fst y
  ξ-snd : {x y : Δ ؛ Γ ⊢ A ∧ B} → x —→ y → snd x —→ snd y
  ξ-let₁ : {p q : Δ ؛ Γ ⊢ □ A} {t : Δ , A ؛ Γ ⊢ B} → p —→ q → letbox p t —→ letbox q t
  ξ-let₂ : {p : Δ ؛ Γ ⊢ □ A} {t u : Δ , A ؛ Γ ⊢ B} → t —→ u → letbox p t —→ letbox p u

infix 3 _—↠_
_—↠_ : Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ A → Set
_—↠_ = Star _—→_

-- A runtime test can use its ordinary argument any number of times. The
-- typing rule of box prevents it from quoting the hole directly.
Context : Formula → Formula → Set
Context A B = ε ؛ ε , A ⊢ B

plug : Context A B → Closed A → Closed B
plug c t = subst (λ ()) (extend (λ ()) t) c

open Instantiation

private
  instantiate-ctx : Substitution → Ctx → Ctx
  instantiate-ctx σ ε = ε
  instantiate-ctx σ (Γ , A) = instantiate-ctx σ Γ , instantiate σ A

  instantiate-var : (σ : Substitution) → Γ ∋ A → instantiate-ctx σ Γ ∋ instantiate σ A
  instantiate-var σ Z = Z
  instantiate-var σ (S x) = S (instantiate-var σ x)

instantiate-term : (σ : Substitution) → Δ ؛ Γ ⊢ A → instantiate-ctx σ Δ ؛ instantiate-ctx σ Γ ⊢ instantiate σ A
instantiate-term σ (var x) = var (instantiate-var σ x)
instantiate-term σ (mvar u) = mvar (instantiate-var σ u)
instantiate-term σ unit = unit
instantiate-term σ (pair t u) = pair (instantiate-term σ t) (instantiate-term σ u)
instantiate-term σ (fst t) = fst (instantiate-term σ t)
instantiate-term σ (snd t) = snd (instantiate-term σ t)
instantiate-term σ (lam t) = lam (instantiate-term σ t)
instantiate-term σ (f · x) = instantiate-term σ f · instantiate-term σ x
instantiate-term σ (box t) = box (instantiate-term σ t)
instantiate-term σ (letbox p t) = letbox (instantiate-term σ p) (instantiate-term σ t)

module SubstitutionLaws where
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
  private variable Δ₁ Δ₂ Γ₁ Γ₂ : Ctx

  -- Compare two successive renamings by their action on each variable.
  private
    square : (a : Ren Δ Δ₁) (b : Ren Δ₁ Δ′) (c : Ren Δ Δ₂) (d : Ren Δ₂ Δ′) →
      (i : Ren Γ Γ₁) (j : Ren Γ₁ Γ′) (k : Ren Γ Γ₂) (l : Ren Γ₂ Γ′) →
      (∀ {T} (u : Δ ∋ T) → b (a u) ≡ d (c u)) →
      (∀ {T} (x : Γ ∋ T) → j (i x) ≡ l (k x)) → (t : Δ ؛ Γ ⊢ A) →
      rename b j (rename a i t) ≡ rename d l (rename c k t)
    square a b c d i j k l m v (var x) = cong var (v x)
    square a b c d i j k l m v (mvar u) = cong mvar (m u)
    square a b c d i j k l m v unit = refl
    square a b c d i j k l m v (pair t u) = cong₂ pair (square a b c d i j k l m v t) (square a b c d i j k l m v u)
    square a b c d i j k l m v (fst t) = cong fst (square a b c d i j k l m v t)
    square a b c d i j k l m v (snd t) = cong snd (square a b c d i j k l m v t)
    square a b c d i j k l m v (t · u) = cong₂ _·_ (square a b c d i j k l m v t) (square a b c d i j k l m v u)
    square a b c d i j k l m v (lam t) = cong lam (square a b c d (lift i) (lift j) (lift k) (lift l) m
      (λ { Z → refl ; (S x) → cong S_ (v x) }) t)
    square a b c d i j k l m v (box t) = cong box (square a b c d (λ ()) (λ ()) (λ ()) (λ ()) m (λ ()) t)
    square a b c d i j k l m v (letbox p t) = cong₂ letbox (square a b c d i j k l m v p)
      (square (lift a) (lift b) (lift c) (lift d) i j k l (λ { Z → refl ; (S u) → cong S_ (m u) }) v t)

    rename-id : (a : Ren Δ Δ) (b : Ren Γ Γ) →
      (∀ {T} (u : Δ ∋ T) → a u ≡ u) → (∀ {T} (x : Γ ∋ T) → b x ≡ x) →
      (t : Δ ؛ Γ ⊢ A) → rename a b t ≡ t
    rename-id a b m v (var x) = cong var (v x)
    rename-id a b m v (mvar u) = cong mvar (m u)
    rename-id a b m v unit = refl
    rename-id a b m v (pair t u) = cong₂ pair (rename-id a b m v t) (rename-id a b m v u)
    rename-id a b m v (fst t) = cong fst (rename-id a b m v t)
    rename-id a b m v (snd t) = cong snd (rename-id a b m v t)
    rename-id a b m v (t · u) = cong₂ _·_ (rename-id a b m v t) (rename-id a b m v u)
    rename-id a b m v (lam t) = cong lam (rename-id a (lift b) m (λ { Z → refl ; (S x) → cong S_ (v x) }) t)
    rename-id a b m v (box t) = cong box (rename-id a (λ ()) m (λ ()) t)
    rename-id a b m v (letbox p t) = cong₂ letbox (rename-id a b m v p)
      (rename-id (lift a) b (λ { Z → refl ; (S u) → cong S_ (m u) }) v t)

    -- Renaming the inputs of a substitution or its outputs gives the same
    -- terms when the two environments agree on variables.
    commute : (a : Ren Δ Δ₁) (b : Ren Γ Γ₁) (c : Ren Δ₂ Δ′) (d : Ren Γ₂ Γ′)
      (μ : Env Δ₁ (Δ′ ؛ ε ⊢_)) (γ : Env Γ₁ (Δ′ ؛ Γ′ ⊢_)) (ν : Env Δ (Δ₂ ؛ ε ⊢_)) (δ : Env Γ (Δ₂ ؛ Γ₂ ⊢_)) →
      (∀ {T} (u : Δ ∋ T) → μ (a u) ≡ rename c (λ ()) (ν u)) →
      (∀ {T} (x : Γ ∋ T) → γ (b x) ≡ rename c d (δ x)) → (t : Δ ؛ Γ ⊢ A) →
      subst μ γ (rename a b t) ≡ rename c d (subst ν δ t)
    commute a b c d μ γ ν δ m v (var x) = v x
    commute a b c d μ γ ν δ m v (mvar u) = trans (cong (rename (λ y → y) (λ ())) (m u))
      (square c (λ y → y) (λ y → y) c (λ ()) (λ ()) (λ ()) d (λ _ → refl) (λ ()) (ν u))
    commute a b c d μ γ ν δ m v unit = refl
    commute a b c d μ γ ν δ m v (pair t u) = cong₂ pair (commute a b c d μ γ ν δ m v t) (commute a b c d μ γ ν δ m v u)
    commute a b c d μ γ ν δ m v (fst t) = cong fst (commute a b c d μ γ ν δ m v t)
    commute a b c d μ γ ν δ m v (snd t) = cong snd (commute a b c d μ γ ν δ m v t)
    commute a b c d μ γ ν δ m v (t · u) = cong₂ _·_ (commute a b c d μ γ ν δ m v t) (commute a b c d μ γ ν δ m v u)
    commute a b c d μ γ ν δ m v (lam t) = cong lam (commute a (lift b) c (lift d) μ _ ν _ m
      (λ { Z → refl ; (S x) → trans (cong (rename (λ y → y) S_) (v x))
        (square c (λ y → y) (λ y → y) c d S_ S_ (lift d) (λ _ → refl) (λ _ → refl) (δ x)) }) t)
    commute a b c d μ γ ν δ m v (box t) = cong box (commute a (λ ()) c (λ ()) μ (λ ()) ν (λ ()) m (λ ()) t)
    commute a b c d μ γ ν δ m v (letbox p t) = cong₂ letbox (commute a b c d μ γ ν δ m v p)
      (commute (lift a) b (lift c) d _ _ _ _
        (λ { Z → refl ; (S u) → trans (cong (rename S_ (λ ())) (m u))
          (square c S_ S_ (lift c) (λ ()) (λ ()) (λ ()) (λ ()) (λ _ → refl) (λ ()) (ν u)) })
        (λ x → trans (cong (rename S_ (λ y → y)) (v x))
          (square c S_ S_ (lift c) d (λ y → y) (λ y → y) d (λ _ → refl) (λ _ → refl) (δ x))) t)

  identity-renaming : (t : Δ ؛ Γ ⊢ A) → rename (λ u → u) (λ x → x) t ≡ t
  identity-renaming = rename-id (λ u → u) (λ x → x) (λ _ → refl) (λ _ → refl)

  subst-id : (μ : Env Δ (Δ ؛ ε ⊢_)) (γ : Env Γ (Δ ؛ Γ ⊢_)) →
    (∀ {T} (u : Δ ∋ T) → μ u ≡ mvar u) → (∀ {T} (x : Γ ∋ T) → γ x ≡ var x) →
    (t : Δ ؛ Γ ⊢ A) → subst μ γ t ≡ t
  subst-id μ γ m v (var x) = v x
  subst-id μ γ m v (mvar u) = cong (rename (λ y → y) (λ ())) (m u)
  subst-id μ γ m v unit = refl
  subst-id μ γ m v (pair t u) = cong₂ pair (subst-id μ γ m v t) (subst-id μ γ m v u)
  subst-id μ γ m v (fst t) = cong fst (subst-id μ γ m v t)
  subst-id μ γ m v (snd t) = cong snd (subst-id μ γ m v t)
  subst-id μ γ m v (t · u) = cong₂ _·_ (subst-id μ γ m v t) (subst-id μ γ m v u)
  subst-id μ γ m v (lam t) = cong lam (subst-id μ _ m (λ { Z → refl ; (S x) → cong (rename (λ y → y) S_) (v x) }) t)
  subst-id μ γ m v (box t) = cong box (subst-id μ (λ ()) m (λ ()) t)
  subst-id μ γ m v (letbox p t) = cong₂ letbox (subst-id μ γ m v p) (subst-id _ _
    (λ { Z → refl ; (S u) → cong (rename S_ (λ ())) (m u) }) (λ x → cong (rename S_ (λ y → y)) (v x)) t)

  -- Compose the modal and ordinary parts of two simultaneous substitutions.
  -- The modal part is itself instantiated with an empty ordinary environment.
  compose-subst : (μ : Env Δ₁ (Δ′ ؛ ε ⊢_)) (γ : Env Γ₁ (Δ′ ؛ Γ′ ⊢_))
    (ν : Env Δ (Δ₁ ؛ ε ⊢_)) (δ : Env Γ (Δ₁ ؛ Γ₁ ⊢_)) (μ′ : Env Δ (Δ′ ؛ ε ⊢_)) (γ′ : Env Γ (Δ′ ؛ Γ′ ⊢_)) →
    (∀ {T} (u : Δ ∋ T) → subst μ (λ ()) (ν u) ≡ μ′ u) → (∀ {T} (x : Γ ∋ T) → subst μ γ (δ x) ≡ γ′ x) →
    (t : Δ ؛ Γ ⊢ A) → subst μ γ (subst ν δ t) ≡ subst μ′ γ′ t
  compose-subst μ γ ν δ μ′ γ′ m v (var x) = v x
  compose-subst μ γ ν δ μ′ γ′ m v (mvar u) = trans
    (commute (λ y → y) (λ ()) (λ y → y) (λ ()) μ γ μ (λ ())
      (λ y → sym (rename-id (λ x → x) (λ ()) (λ _ → refl) (λ ()) (μ y))) (λ ()) (ν u))
    (cong (rename (λ y → y) (λ ())) (m u))
  compose-subst μ γ ν δ μ′ γ′ m v unit = refl
  compose-subst μ γ ν δ μ′ γ′ m v (pair t u) = cong₂ pair (compose-subst μ γ ν δ μ′ γ′ m v t) (compose-subst μ γ ν δ μ′ γ′ m v u)
  compose-subst μ γ ν δ μ′ γ′ m v (fst t) = cong fst (compose-subst μ γ ν δ μ′ γ′ m v t)
  compose-subst μ γ ν δ μ′ γ′ m v (snd t) = cong snd (compose-subst μ γ ν δ μ′ γ′ m v t)
  compose-subst μ γ ν δ μ′ γ′ m v (t · u) = cong₂ _·_ (compose-subst μ γ ν δ μ′ γ′ m v t) (compose-subst μ γ ν δ μ′ γ′ m v u)
  compose-subst μ γ ν δ μ′ γ′ m v (lam t) = cong lam (compose-subst μ _ ν _ μ′ _ m
    (λ { Z → refl ; (S x) → trans
      (commute (λ y → y) S_ (λ y → y) S_ μ _ μ γ
        (λ u → sym (rename-id (λ y → y) (λ ()) (λ _ → refl) (λ ()) (μ u))) (λ _ → refl) (δ x))
      (cong (rename (λ y → y) S_) (v x)) }) t)
  compose-subst μ γ ν δ μ′ γ′ m v (box t) = cong box (compose-subst μ (λ ()) ν (λ ()) μ′ (λ ()) m (λ ()) t)
  compose-subst μ γ ν δ μ′ γ′ m v (letbox p t) = cong₂ letbox (compose-subst μ γ ν δ μ′ γ′ m v p)
    (compose-subst _ _ _ _ _ _
      (λ { Z → refl ; (S u) → trans (commute S_ (λ ()) S_ (λ ()) _ (λ ()) μ (λ ()) (λ _ → refl) (λ ()) (ν u))
        (cong (rename S_ (λ ())) (m u)) })
      (λ x → trans (commute S_ (λ y → y) S_ (λ y → y) _ _ μ γ (λ _ → refl) (λ _ → refl) (δ x))
        (cong (rename S_ (λ y → y)) (v x))) t)

  -- A closed term is unchanged by any renaming or substitution back to ε ؛ ε.
  rename-closed : (t : ε ؛ ε ⊢ A) → rename (λ x → x) (λ ()) t ≡ t
  rename-closed t = rename-id (λ x → x) (λ ()) (λ ()) (λ ()) t

  close-weaken : (a : Ren ε Δ) (b : Ren ε Γ) (μ : Env Δ (ε ؛ ε ⊢_)) (γ : Env Γ (ε ؛ ε ⊢_))
    (t : ε ؛ ε ⊢ A) → subst μ γ (rename a b t) ≡ t
  close-weaken a b μ γ t = trans (commute a b (λ x → x) (λ ()) μ γ (λ ()) (λ ()) (λ ()) (λ ()) t)
    (trans (rename-closed _) (subst-id (λ ()) (λ ()) (λ ()) (λ ()) t))
