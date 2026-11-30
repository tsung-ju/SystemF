module SystemF.VariableSubstitution where

open import SystemF
open import SystemF.SyntaxTree using (term-index; map-index; ctx-ren-index; ext′-index; variable-injective; unpack)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Function using (id; _∘_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂; trans; sym)

private variable
  Δ Θ : TypeContext
  Γ Γ′ Ψ Ψ′ : Context Δ
  A B : Type Δ

-- Substitution of a variable is an ordinary renaming.
replace : Δ ؛ Γ ∋ A → Rename Δ (Γ , A) Γ
replace x Z = x
replace x (S y) = y

replace-law : (M : Δ ؛ Γ , A ⊢ B) (x : Δ ؛ Γ ∋ A) → M [ ` x ] ≡ rename (replace x) M
replace-law M x = trans (subst-cong (λ { Z → refl ; (S _) → refl }) M)
  (trans (subst-∘ `_ (replace x) M) (subst-` _))

-- Every variable under a fresh type binder comes from the original context.
all-weakened : ∀ {Δ} {Γ : Context Δ} (P : ∀ {T} → Δ ,· ؛ ctxWeaken Γ ∋ T → Set) →
  (∀ {T} (x : Δ ؛ Γ ∋ T) → P (∋-map typeWeaken x)) → ∀ {T} (x : Δ ,· ؛ ctxWeaken Γ ∋ T) → P x
all-weakened {Γ = Γ , _} P h Z = h Z
all-weakened {Γ = Γ , _} P h (S x) = all-weakened (P ∘ S_) (h ∘ S_) x

rename-id : (M : Δ ؛ Γ ⊢ A) → rename id M ≡ M
rename-id M = trans (sym (subst-` (rename id M))) (trans (sym (subst-∘ `_ id M)) (subst-` M))

private
  Indexed : (ℕ → ℕ) → Rename Δ Γ Γ′ → Set
  Indexed f ρ = ∀ {T} x → term-index (ρ {T} x) ≡ f (term-index x)

  lift : (ℕ → ℕ) → ℕ → ℕ
  lift f zero = zero
  lift f (suc n) = suc (f n)

  lifted : (f : ℕ → ℕ) (ρ : Rename Δ Γ Γ′) → Indexed f ρ → Indexed (lift f) (ext {B = B} ρ)
  lifted f ρ h Z = refl
  lifted f ρ h (S x) = cong suc (h x)

  -- The renamings inserted by type abstraction preserve de Bruijn indices.
  -- Compare both paths after those renamings, so the induction also covers Λ.
  types-rename : (φ : TypeRename Δ Θ) (ρ : Rename Δ Γ Γ′) {Ξ : Context Θ}
    (a : Rename Θ (ctxRename φ Γ′) Ξ) (b : Rename Θ (ctxRename φ Γ) Ξ) (f : ℕ → ℕ) →
    Indexed f ρ → Indexed id a → Indexed f b → (M : Δ ؛ Γ ⊢ A) →
    rename a (⊢-typeRename φ (rename ρ M)) ≡ rename b (⊢-typeRename φ M)
  types-rename φ ρ a b f r p q (` x) = unpack (variable-injective _ _
    (trans (p _) (trans (map-index (typeRename φ) (ρ x)) (trans (r x)
      (sym (trans (q _) (cong f (map-index (typeRename φ) x))))))))
  types-rename φ ρ a b f r p q (ƛ M) = cong ƛ_ (types-rename φ (ext ρ) (ext a) (ext b) (lift f)
    (lifted f ρ r) (λ { Z → refl ; (S x) → cong suc (p x) }) (lifted f b q) M)
  types-rename φ ρ a b f r p q (M · N) = cong₂ _·_ (types-rename φ ρ a b f r p q M) (types-rename φ ρ a b f r p q N)
  types-rename φ ρ a b f r p q (Λ M) = cong Λ_ (trans (sym (rename-∘ (ext' a) (ctxWeaken-ctxRename φ) _))
    (trans (types-rename (typeExt φ) (ext' ρ) (ext' a ∘ ctxWeaken-ctxRename φ) (ext' b ∘ ctxWeaken-ctxRename φ) f
      (ext′-index ρ f r) (λ x → trans (ext′-index a id p _) (ctx-ren-index φ x))
      (λ x → trans (ext′-index b f q _) (cong f (ctx-ren-index φ x))) M) (rename-∘ (ext' b) (ctxWeaken-ctxRename φ) _)))
  types-rename φ ρ a b f r p q (_∙_ {A = U} M T) with typeRename φ (U [ T ]ₜ) | typeRename-[]ₜ φ U T
  ... | _ | refl = cong (_∙ typeRename φ T) (types-rename φ ρ a b f r p q M)

  commute-types : (φ : TypeRename Δ Θ) (ρ : Rename Δ Γ Γ′)
    (τ : Rename Θ (ctxRename φ Γ) (ctxRename φ Γ′)) (f : ℕ → ℕ) → Indexed f ρ → Indexed f τ →
    (M : Δ ؛ Γ ⊢ A) → ⊢-typeRename φ (rename ρ M) ≡ rename τ (⊢-typeRename φ M)
  commute-types φ ρ τ f r s M = trans (sym (rename-id _)) (types-rename φ ρ id τ f r (λ _ → refl) s M)

  replace-index : ℕ → ℕ → ℕ
  replace-index k zero = k
  replace-index k (suc n) = n

  indexed-replace : (x : Δ ؛ Γ ∋ A) → Indexed (replace-index (term-index x)) (replace x)
  indexed-replace x Z = refl
  indexed-replace x (S _) = refl

  -- Rename the images of a simultaneous substitution.
  rename-subst : (ρ : Rename Δ Ψ Ψ′) (f : ℕ → ℕ) → Indexed f ρ → (σ : Subst Δ Γ Ψ) (τ : Subst Δ Γ Ψ′) →
    (∀ {T} (x : Δ ؛ Γ ∋ T) → rename ρ (σ x) ≡ τ x) → (M : Δ ؛ Γ ⊢ A) → rename ρ (subst σ M) ≡ subst τ M
  rename-subst ρ f r σ τ h (` x) = h x
  rename-subst ρ f r σ τ h (ƛ M) = cong ƛ_ (rename-subst (ext ρ) (lift f) (lifted f ρ r) (exts σ) (exts τ)
    (λ { Z → refl ; (S x) → trans (sym (rename-∘ (ext ρ) S_ (σ x)))
      (trans (rename-∘ S_ ρ (σ x)) (cong (rename S_) (h x))) }) M)
  rename-subst ρ f r σ τ h (M · N) = cong₂ _·_ (rename-subst ρ f r σ τ h M) (rename-subst ρ f r σ τ h N)
  rename-subst ρ f r σ τ h (Λ M) = cong Λ_ (rename-subst (ext' ρ) f (ext′-index ρ f r) (exts' σ) (exts' τ)
    (all-weakened _ (λ x → trans (cong (rename (ext' ρ)) (exts'-typeWeaken σ x))
      (trans (sym (commute-types S_ ρ (ext' ρ) f r (ext′-index ρ f r) (σ x)))
        (trans (cong (⊢-typeRename S_) (h x)) (sym (exts'-typeWeaken τ x)))))) M)
  rename-subst ρ f r σ τ h (M ∙ T) = cong (_∙ T) (rename-subst ρ f r σ τ h M)

-- Applying a substituted abstraction to a variable extends its environment.
apply-variable : (σ : Subst Δ Γ Γ′) (x : Δ ؛ Γ′ ∋ A) (M : Δ ؛ Γ , A ⊢ B)
  (τ : Subst Δ (Γ , A) Γ′) → τ Z ≡ ` x → (∀ {T} (y : Δ ؛ Γ ∋ T) → τ (S y) ≡ σ y) →
  subst σ (ƛ M) · ` x —↠ subst τ M
apply-variable σ x M τ z s =
  begin
    subst σ (ƛ M) · ` x
  —→⟨ β-ƛ ⟩
    subst (exts σ) M [ ` x ]
  ≡⟨ replace-law (subst (exts σ) M) x ⟩
    rename (replace x) (subst (exts σ) M)
  ≡⟨ rename-subst (replace x) (replace-index (term-index x)) (indexed-replace x) (exts σ) τ images M ⟩
    subst τ M
  ∎
  where
    open —↠-Reasoning
    images : ∀ {T} (y : _ ؛ _ ∋ T) → rename (replace x) (exts σ y) ≡ τ y
    images Z = sym z
    images (S y) = trans (sym (rename-∘ (replace x) S_ (σ y))) (trans (rename-id _) (sym (s y)))

-- Opening code at a guard only contracts (λx. M) y, with y a variable.
-- These steps can be performed simultaneously, even below type binders.
data _OpensTo_ {Δ Γ} : {T : Type Δ} → Δ ؛ Γ ⊢ T → Δ ؛ Γ ⊢ T → Set where
  same : (M : Δ ؛ Γ ⊢ A) → M OpensTo M
  beta : (M : Δ ؛ Γ , A ⊢ B) (x : Δ ؛ Γ ∋ A) {N : Δ ؛ Γ ⊢ B} →
    rename (replace x) M ≡ N → ((ƛ M) · ` x) OpensTo N

private
  rename-opens : (ρ : Rename Δ Γ Γ′) {M N : Δ ؛ Γ ⊢ A} → M OpensTo N → rename ρ M OpensTo rename ρ N
  rename-opens ρ (same M) = same _
  rename-opens ρ (beta M x refl) = beta _ _ (trans (sym (rename-∘ (replace (ρ x)) (ext ρ) M))
    (trans (rename-cong (λ { Z → refl ; (S _) → refl }) M) (rename-∘ ρ (replace x) M)))

  types-open : (φ : TypeRename Δ Θ) {M N : Δ ؛ Γ ⊢ A} → M OpensTo N → ⊢-typeRename φ M OpensTo ⊢-typeRename φ N
  types-open φ (same M) = same _
  types-open φ (beta M x refl) = beta _ _ (sym (commute-types φ (replace x) (replace (∋-map (typeRename φ) x))
    (replace-index (term-index x)) (indexed-replace x) (λ { Z → map-index (typeRename φ) x ; (S _) → refl }) M))

  reduce : {M N : Δ ؛ Γ ⊢ A} → M OpensTo N → M —↠ N
  reduce (same M) = done M
  reduce (beta M x {N} e) =
    begin
      (ƛ M) · ` x
    —→⟨ β-ƛ ⟩
      M [ ` x ]
    ≡⟨ trans (replace-law M x) e ⟩
      N
    ∎
    where open —↠-Reasoning

subst-opens : (σ τ : Subst Δ Γ Γ′) → (∀ {T} (x : Δ ؛ Γ ∋ T) → σ x OpensTo τ x) →
  (M : Δ ؛ Γ ⊢ A) → subst σ M —↠ subst τ M
subst-opens σ τ h (` x) = reduce (h x)
subst-opens σ τ h (ƛ M) = ƛ-cong (subst-opens (exts σ) (exts τ) (λ { Z → same _ ; (S x) → rename-opens S_ (h x) }) M)
subst-opens σ τ h (M · N) = —↠-trans (·-congₗ (subst-opens σ τ h M)) (·-congᵣ (subst-opens σ τ h N))
subst-opens σ τ h (Λ M) = Λ-cong (subst-opens (exts' σ) (exts' τ) (all-weakened _ lift-entry) M)
  where
    lift-entry : ∀ {T} (x : _ ؛ _ ∋ T) → exts' σ (∋-map typeWeaken x) OpensTo exts' τ (∋-map typeWeaken x)
    lift-entry x rewrite exts'-typeWeaken σ x | exts'-typeWeaken τ x = types-open S_ (h x)
subst-opens σ τ h (M ∙ T) = ∙-congₗ (subst-opens σ τ h M)

open-at-fresh : (M : Δ ؛ Γ , A ⊢ B) → (rename S_ (ƛ M) · ` Z) OpensTo M
open-at-fresh M = beta _ Z (trans (sym (rename-∘ (replace Z) (ext S_) M))
  (trans (rename-cong (λ { Z → refl ; (S _) → refl }) M) (rename-id M)))

-- Substituting under a term binder preserves a weakened term.
weaken-subst : (σ : Subst Δ Γ Γ′) (M : Δ ؛ Γ ⊢ A) →
  subst (exts {B = B} σ) (rename S_ M) ≡ rename S_ (subst σ M)
weaken-subst σ M = trans (sym (subst-∘ (exts σ) S_ M))
  (sym (rename-subst S_ suc (λ _ → refl) σ _ (λ _ → refl) M))

private
  open import SystemF.SyntaxTree using (rename-instantiate)

  rename-step : (ρ : Rename Δ Γ Γ′) (f : ℕ → ℕ) → Indexed f ρ →
    ∀ {M N : Δ ؛ Γ ⊢ A} → M —→ N → rename ρ M —→ rename ρ N
  rename-step ρ f h (β-ƛ {M = M} {N}) = Eq.subst ((ƛ rename (ext ρ) M) · rename ρ N —→_) (trans (sym (subst-∘ (Z↦ (rename ρ N)) (ext ρ) M))
    (sym (rename-subst ρ f h (Z↦ N) _ (λ { Z → refl ; (S _) → refl }) M))) β-ƛ
  rename-step ρ f h (β-Λ {M = M} {B}) = Eq.subst ((Λ rename (ext' ρ) M) ∙ B —→_) (rename-instantiate ρ f h M B) β-Λ
  rename-step ρ f h (ξ-ƛ r) = ξ-ƛ (rename-step (ext ρ) (lift f) (lifted f ρ h) r)
  rename-step ρ f h (ξ-·ₗ r) = ξ-·ₗ (rename-step ρ f h r)
  rename-step ρ f h (ξ-·ᵣ r) = ξ-·ᵣ (rename-step ρ f h r)
  rename-step ρ f h (ξ-Λ r) = ξ-Λ (rename-step (ext' ρ) f (ext′-index ρ f h) r)
  rename-step ρ f h (ξ-∙ₗ r) = ξ-∙ₗ (rename-step ρ f h r)

weaken-reduction : {M N : Δ ؛ Γ ⊢ A} → M —↠ N → rename (S_ {B = B}) M —↠ rename S_ N
weaken-reduction (done M) = done _
weaken-reduction (step M r rs) = step _ (rename-step S_ suc (λ _ → refl) r) (weaken-reduction rs)
