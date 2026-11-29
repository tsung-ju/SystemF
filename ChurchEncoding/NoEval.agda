module ChurchEncoding.NoEval where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤m⊔n; m≤n⊔m; 1+n≰n)
open import Data.Product using (_×_; _,_) renaming (Σ to Sigma)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import SystemF renaming (_,_ to _,ᶜ_)
open import ChurchEncoding using (Closed; Code; Tree; leaf; fork; encode; ⌜_⌝; term-tree; gfix; gfix-spec; cancel)

variable
  Δ Δ′ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ
  k : ℕ

IsEvaluator : ∀ {A} → Closed (Code ⇒ A) → Set
IsEvaluator {A} e = (m : Closed A) → e · ⌜ m ⌝ —↠ m

-- The System T diagonal argument also gives an ordinary fixed point of every
-- endomorphism at any type where an evaluator exists.
eval⇒fixpoint : ∀ {A} (e : Closed (Code ⇒ A)) → IsEvaluator e → (f : Closed (A ⇒ A))
  → Sigma (Closed A) (λ m → m —↠ f · m)
eval⇒fixpoint e evaluates f = m , (begin
    m
  —↠⟨ gfix-spec d ⟩
    d · ⌜ m ⌝
  —→⟨ β-ƛ ⟩
    (rename S_ f [ ⌜ m ⌝ ]) · ((rename S_ e [ ⌜ m ⌝ ]) · ⌜ m ⌝)
  ≡⟨ P.cong₂ (λ f′ e′ → f′ · (e′ · ⌜ m ⌝)) (cancel f ⌜ m ⌝) (cancel e ⌜ m ⌝) ⟩
    f · (e · ⌜ m ⌝)
  —↠⟨ ·-congᵣ (evaluates m) ⟩
    f · m
  ∎)
  where
    open —↠-Reasoning
    d = ƛ rename S_ f · (rename S_ e · ` Z)
    m = gfix d

-- In any written type argument, each ∀ binds finitely many occurrences.
-- Capture-avoiding substitution preserves that count for each surviving binder.
module TypeArguments where
  Weights : TypeContext → Set
  Weights Δ = Δ ∋· → ℕ

  extend : ℕ → Weights Δ → Weights (Δ ,·)
  extend n w Z = n
  extend n w (S x) = w x

  weight : Weights Δ → Type Δ → ℕ
  weight w (` x) = w x
  weight w (A ⇒ B) = weight w A + weight w B
  weight w `⊥ = 0
  weight w (`∀ A) = weight (extend 0 w) A

  -- Count only occurrences of the most recently bound type variable.
  occurrences : Type (Δ ,·) → ℕ
  occurrences = weight (extend 1 (λ _ → 0))

  weight-zero : (w : Weights Δ) → (∀ x → w x ≡ 0) → (T : Type Δ) → weight w T ≡ 0
  weight-zero w h (` x) = h x
  weight-zero w h (A ⇒ B) rewrite weight-zero w h A | weight-zero w h B = refl
  weight-zero w h `⊥ = refl
  weight-zero w h (`∀ T) = weight-zero (extend 0 w) (λ { Z → refl ; (S x) → h x }) T

  weight-rename : (ρ : TypeRename Δ Δ′) (w : Weights Δ) (v : Weights Δ′)
    → (∀ x → v (ρ x) ≡ w x) → (T : Type Δ) → weight v (typeRename ρ T) ≡ weight w T
  weight-rename ρ w v h (` x) = h x
  weight-rename ρ w v h (A ⇒ B) = P.cong₂ _+_ (weight-rename ρ w v h A) (weight-rename ρ w v h B)
  weight-rename ρ w v h `⊥ = refl
  weight-rename ρ w v h (`∀ T) = weight-rename (typeExt ρ) (extend 0 w) (extend 0 v)
    (λ { Z → refl ; (S x) → h x }) T

  weight-subst : (σ : TypeSubst Δ Δ′) (w : Weights Δ) (v : Weights Δ′)
    → (∀ x → weight v (σ x) ≡ w x) → (T : Type Δ) → weight v (typeSubst σ T) ≡ weight w T
  weight-subst σ w v h (` x) = h x
  weight-subst σ w v h (A ⇒ B) = P.cong₂ _+_ (weight-subst σ w v h A) (weight-subst σ w v h B)
  weight-subst σ w v h `⊥ = refl
  weight-subst σ w v h (`∀ T) = weight-subst (typeExts σ) (extend 0 w) (extend 0 v)
    (λ { Z → refl ; (S x) → P.trans (weight-rename S_ v (extend 0 v) (λ _ → refl) (σ x)) (h x) }) T

  TypeBound : ℕ → Type Δ → Set
  TypeBound k (` _) = ⊤
  TypeBound k (A ⇒ B) = TypeBound k A × TypeBound k B
  TypeBound k `⊥ = ⊤
  TypeBound k (`∀ T) = (occurrences T ≤ k) × TypeBound k T

  rename-bound : (ρ : TypeRename Δ Δ′) (T : Type Δ) → TypeBound k T → TypeBound k (typeRename ρ T)
  rename-bound ρ (` _) h = tt
  rename-bound ρ (A ⇒ B) (a , b) = rename-bound ρ A a , rename-bound ρ B b
  rename-bound ρ `⊥ h = tt
  rename-bound ρ (`∀ T) (n , h)
    rewrite weight-rename (typeExt ρ) (extend 1 (λ _ → 0)) (extend 1 (λ _ → 0))
              (λ { Z → refl ; (S _) → refl }) T = n , rename-bound (typeExt ρ) T h

  subst-bound : (σ : TypeSubst Δ Δ′) → (∀ x → TypeBound k (σ x)) → (T : Type Δ)
    → TypeBound k T → TypeBound k (typeSubst σ T)
  subst-bound σ s (` x) h = s x
  subst-bound σ s (A ⇒ B) (a , b) = subst-bound σ s A a , subst-bound σ s B b
  subst-bound σ s `⊥ h = tt
  subst-bound σ s (`∀ T) (n , h)
    rewrite weight-subst (typeExts σ) (extend 1 (λ _ → 0)) (extend 1 (λ _ → 0))
              (λ { Z → refl ; (S x) → P.trans (weight-rename S_ (λ _ → 0) (extend 1 (λ _ → 0))
                  (λ _ → refl) (σ x)) (weight-zero _ (λ _ → refl) (σ x)) }) T =
    n , subst-bound (typeExts σ) (λ { Z → tt ; (S x) → rename-bound S_ (σ x) (s x) }) T h

  Bounded : ℕ → Δ ؛ Γ ⊢ A → Set
  Bounded k (` _) = ⊤
  Bounded k (ƛ m) = Bounded k m
  Bounded k (f · x) = Bounded k f × Bounded k x
  Bounded k (Λ m) = Bounded k m
  Bounded k (f ∙ T) = Bounded k f × TypeBound k T

  rename-term : (ρ : Rename Δ Γ Γ′) (m : Δ ؛ Γ ⊢ A) → Bounded k m → Bounded k (rename ρ m)
  rename-term ρ (` _) h = tt
  rename-term ρ (ƛ m) h = rename-term (ext ρ) m h
  rename-term ρ (f · x) (a , b) = rename-term ρ f a , rename-term ρ x b
  rename-term ρ (Λ m) h = rename-term (ext' ρ) m h
  rename-term ρ (f ∙ T) (a , b) = rename-term ρ f a , b

  rename-types : (ρ : TypeRename Δ Δ′) (m : Δ ؛ Γ ⊢ A) → Bounded k m → Bounded k (⊢-typeRename ρ m)
  rename-types ρ (` _) h = tt
  rename-types ρ (ƛ m) h = rename-types ρ m h
  rename-types ρ (f · x) (a , b) = rename-types ρ f a , rename-types ρ x b
  rename-types ρ (Λ m) h = rename-term (ctxWeaken-ctxRename ρ) (⊢-typeRename (typeExt ρ) m)
    (rename-types (typeExt ρ) m h)
  rename-types ρ (_∙_ {A = U} f T) (a , b) with typeRename ρ (U [ T ]ₜ) | typeRename-[]ₜ ρ U T
  ... | _ | refl = rename-types ρ f a , rename-bound ρ T b

  subst-types : (σ : TypeSubst Δ Δ′) → (∀ x → TypeBound k (σ x)) → (m : Δ ؛ Γ ⊢ A)
    → Bounded k m → Bounded k (⊢-typeSubst σ m)
  subst-types σ s (` _) h = tt
  subst-types σ s (ƛ m) h = subst-types σ s m h
  subst-types σ s (f · x) (a , b) = subst-types σ s f a , subst-types σ s x b
  subst-types σ s (Λ m) h = rename-term (ctxWeaken-ctxSubst σ) (⊢-typeSubst (typeExts σ) m) (subst-types (typeExts σ)
    (λ { Z → tt ; (S x) → rename-bound S_ (σ x) (s x) }) m h)
  subst-types σ s (_∙_ {A = U} f T) (a , b) with typeSubst σ (U [ T ]ₜ) | typeSubst-[]ₜ σ U T
  ... | _ | refl = subst-types σ s f a , subst-bound σ s T b

  under-type-lambda : (σ : Subst Δ Γ Γ′) → (∀ {B} (x : Δ ؛ Γ ∋ B) → Bounded k (σ x))
    → ∀ {T} (x : Δ ,· ؛ ctxWeaken Γ ∋ T) → Bounded k (exts' σ x)
  under-type-lambda {Γ = Γ ,ᶜ _} σ s Z = rename-types S_ (σ Z) (s Z)
  under-type-lambda {Γ = Γ ,ᶜ _} σ s (S x) = under-type-lambda (λ v → σ (S v)) (λ v → s (S v)) x

  subst-term : (σ : Subst Δ Γ Γ′) → (∀ {B} (x : Δ ؛ Γ ∋ B) → Bounded k (σ x))
    → (m : Δ ؛ Γ ⊢ A) → Bounded k m → Bounded k (subst σ m)
  subst-term σ s (` x) h = s x
  subst-term σ s (ƛ m) h = subst-term (exts σ) (λ { Z → tt ; (S x) → rename-term S_ (σ x) (s x) }) m h
  subst-term σ s (f · x) (a , b) = subst-term σ s f a , subst-term σ s x b
  subst-term σ s (Λ m) h = subst-term (exts' σ) (under-type-lambda σ s) m h
  subst-term σ s (f ∙ T) (a , b) = subst-term σ s f a , b

  preserve : {m n : Δ ؛ Γ ⊢ A} → m —→ n → Bounded k m → Bounded k n
  preserve (β-ƛ {M = m} {N = n}) (a , b) =
    subst-term (Z↦ n) (λ { Z → b ; (S _) → tt }) m a
  preserve (β-Λ {M = m} {B = T}) (a , b) =
    rename-term (ctxSubst-Z↦ₜ-ctxWeaken T) (⊢-typeSubst (Z↦ₜ T) m)
      (subst-types (Z↦ₜ T) (λ { Z → b ; (S _) → tt }) m a)
  preserve (ξ-ƛ r) h = preserve r h
  preserve (ξ-·ₗ r) (a , b) = preserve r a , b
  preserve (ξ-·ᵣ r) (a , b) = a , preserve r b
  preserve (ξ-Λ r) h = preserve r h
  preserve (ξ-∙ₗ r) (a , b) = preserve r a , b

  preserve* : {m n : Δ ؛ Γ ⊢ A} → m —↠ n → Bounded k m → Bounded k n
  preserve* (done _) h = h
  preserve* (step _ r rs) h = preserve* rs (preserve r h)

  type-limit : Type Δ → ℕ
  type-limit (` _) = 0
  type-limit (A ⇒ B) = type-limit A ⊔ type-limit B
  type-limit `⊥ = 0
  type-limit (`∀ T) = occurrences T ⊔ type-limit T

  within-type-limit : (T : Type Δ) → type-limit T ≤ k → TypeBound k T
  within-type-limit (` _) h = tt
  within-type-limit (A ⇒ B) h = within-type-limit A (≤-trans (m≤m⊔n _ _) h) ,
    within-type-limit B (≤-trans (m≤n⊔m _ _) h)
  within-type-limit `⊥ h = tt
  within-type-limit (`∀ T) h = ≤-trans (m≤m⊔n _ _) h , within-type-limit T (≤-trans (m≤n⊔m _ _) h)

  limit : Δ ؛ Γ ⊢ A → ℕ
  limit (` _) = 0
  limit (ƛ m) = limit m
  limit (f · x) = limit f ⊔ limit x
  limit (Λ m) = limit m
  limit (f ∙ T) = limit f ⊔ type-limit T

  within-limit : (m : Δ ؛ Γ ⊢ A) → limit m ≤ k → Bounded k m
  within-limit (` _) h = tt
  within-limit (ƛ m) h = within-limit m h
  within-limit (f · x) h = within-limit f (≤-trans (m≤m⊔n _ _) h) , within-limit x (≤-trans (m≤n⊔m _ _) h)
  within-limit (Λ m) h = within-limit m h
  within-limit (f ∙ T) h = within-limit f (≤-trans (m≤m⊔n _ _) h) , within-type-limit T (≤-trans (m≤n⊔m _ _) h)

  -- A Church tree uses variables and ordinary applications throughout its body.
  bounded-encode : (k : ℕ) (t : Tree) → Bounded k (encode {Δ = ∅} {Γ = ∅} t)
  bounded-encode k leaf = tt
  bounded-encode k (fork l r) = (tt , bounded-encode k l) , bounded-encode k r

  evaluator-bound : ∀ {A} (e : Closed (Code ⇒ A)) (m : Closed A)
    → e · ⌜ m ⌝ —↠ m → Bounded (limit e) m
  evaluator-bound e m steps = preserve* steps (within-limit e ≤-refl , bounded-encode (limit e) (term-tree m))

  -- ∀ X. X ⇒ ⋯ ⇒ X, with k arrows and k + 1 occurrences of X.
  arrows : ℕ → Type (∅ ,·)
  arrows zero = ` Z
  arrows (suc k) = ` Z ⇒ arrows k

  count-arrows : (k : ℕ) → occurrences (arrows k) ≡ suc k
  count-arrows zero = refl
  count-arrows (suc k) = P.cong suc (count-arrows k)

  -- The identity instantiated at that type occurs as a discarded argument.
  -- This keeps the result type fixed while varying the written type argument.
  witness : ∀ {A} → ℕ → Closed A → Closed A
  witness k m = (ƛ rename S_ m) · ((Λ (ƛ_ {A = ` Z} (` Z))) ∙ (`∀ arrows k))

  exceeds-limit : ∀ {A} (k : ℕ) (m : Closed A) → Bounded k (witness k m) → ⊥
  exceeds-limit k m (_ , _ , too-many , _) rewrite count-arrows k = 1+n≰n too-many

-- No closed System F program returns every original term at its result type.
no-eval : ∀ {A} (e : Closed (Code ⇒ A)) → IsEvaluator e → ⊥
no-eval e evaluates = exceeds-limit bound seed (evaluator-bound e m (evaluates m))
  where
    open TypeArguments
    bound = limit e
    seed = e · encode leaf
    m = witness bound seed

-- At this one inhabited type the counterexamples are already β-normal.
-- With R = ⊥ ⇒ ⊥, every λp. p [T] has the same type (∀ X. R) ⇒ R.
module NormalInputs where
  open TypeArguments

  Result : Type ∅
  Result = (`∀ (`⊥ ⇒ `⊥)) ⇒ `⊥ ⇒ `⊥

  example : ℕ → Closed Result
  example n = ƛ ((` Z) ∙ (`∀ arrows n))

  normal-example : (n : ℕ) → Normal (example n)
  normal-example n = ″ (ƛ (‴ ((′ (` Z)) ∙ _)))

  no-eval-normal : (e : Closed (Code ⇒ Result))
    → ((m : Closed Result) → Normal m → e · ⌜ m ⌝ —↠ m) → ⊥
  no-eval-normal e evaluates with evaluator-bound e (example (limit e)) (evaluates _ (normal-example (limit e)))
  ... | _ , too-many , _ rewrite count-arrows (limit e) = 1+n≰n too-many
