module SelfInterpreter.Substitution where

open import SystemF
import SystemF.VariableSubstitution as Var
open import SelfInterpreter using (`Id; □_; `prequote; `quote; swapCtx; open-`quote; `4; `4-`quote)
open import SelfInterpreter public using (□Ctx; BoxSubst; modal-subst; quote-subst; `splice)
open Var using (all-weakened; rename-id)
open import Function using (_∘_; id)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂; sym; trans)

private variable
  Δ Θ : TypeContext
  Γ Γ′ Ψ Ψ′ : Context Δ
  A B : Type Δ

private
  with-guard : Subst Δ Γ (Γ′ , `Id) → Subst Δ (Γ , `Id) (Γ′ , `Id)
  with-guard σ Z = ` Z
  with-guard σ (S x) = σ x

  lookup-quote : (σ : Subst Δ Γ Γ′) (x : Δ ؛ Γ ∋ A) → quote-subst σ (∋-map □_ x) ≡ `quote (σ x)
  lookup-quote σ Z = refl
  lookup-quote σ (S x) = lookup-quote (σ ∘ S_) x

  -- Locate the shared guard as term and type binders are crossed.
  data Guard {Δ} : Context Δ → Context Δ → Set where
    here : Guard Γ (Γ , `Id)
    under : Guard Γ Ψ → Guard (Γ , A) (Ψ , A)

  guard : Guard Γ Ψ → Δ ؛ Ψ ∋ `Id
  guard here = Z
  guard (under g) = S guard g

  embed : Guard Γ Ψ → Rename Δ Γ Ψ
  embed here x = S x
  embed (under g) x = ext (embed g) x

  types : (φ : TypeRename Δ Θ) → Guard Γ Ψ → Guard (ctxRename φ Γ) (ctxRename φ Ψ)
  types φ here = here
  types φ (under g) = under (types φ g)

  pre : Guard Γ Ψ → Δ ؛ Γ ⊢ A → Δ ؛ Ψ ⊢ A
  pre g (` x) = ` embed g x
  pre g (ƛ M) = ƛ pre (under g) M
  pre g (_·_ {A = A} {B} M N) = (` guard g ∙ (A ⇒ B)) · pre g M · pre g N
  pre g (Λ M) = Λ pre (types S_ g) M
  pre g (_∙_ {A = A} M B) = ((` guard g ∙ `∀ A) · pre g M) ∙ B

  map-guard : (φ : TypeRename Δ Θ) (g : Guard Γ Ψ) →
    ∋-map (typeRename φ) (guard g) ≡ guard (types φ g)
  map-guard φ here = refl
  map-guard φ (under g) = cong S_ (map-guard φ g)

  map-embed : (φ : TypeRename Δ Θ) (g : Guard Γ Ψ) (x : Δ ؛ Γ ∋ A) →
    ∋-map (typeRename φ) (embed g x) ≡ embed (types φ g) (∋-map (typeRename φ) x)
  map-embed φ here x = refl
  map-embed φ (under g) Z = refl
  map-embed φ (under g) (S x) = cong S_ (map-embed φ g x)

  pre-rename : (g : Guard Γ Ψ) (h : Guard Γ′ Ψ′) (ρ : Rename Δ Γ Γ′) (τ : Rename Δ Ψ Ψ′) →
    τ (guard g) ≡ guard h → (∀ {T} (x : Δ ؛ Γ ∋ T) → τ (embed g x) ≡ embed h (ρ x)) →
    (M : Δ ؛ Γ ⊢ A) → rename τ (pre g M) ≡ pre h (rename ρ M)
  pre-rename g h ρ τ i v (` x) = cong `_ (v x)
  pre-rename g h ρ τ i v (ƛ M) = cong ƛ_ (pre-rename (under g) (under h) (ext ρ) (ext τ)
    (cong S_ i) (λ { Z → refl ; (S x) → cong S_ (v x) }) M)
  pre-rename g h ρ τ i v (M · N) rewrite i =
    cong₂ (λ f x → (` guard h ∙ _) · f · x) (pre-rename g h ρ τ i v M) (pre-rename g h ρ τ i v N)
  pre-rename g h ρ τ i v (Λ M) = cong Λ_ (pre-rename (types S_ g) (types S_ h) (ext' ρ) (ext' τ)
    (trans (cong (ext' τ) (sym (map-guard S_ g))) (trans (ext'-typeWeaken τ (guard g))
      (trans (cong (∋-map typeWeaken) i) (map-guard S_ h))))
    (all-weakened _ (λ x → trans (cong (ext' τ) (sym (map-embed S_ g x)))
      (trans (ext'-typeWeaken τ (embed g x)) (trans (cong (∋-map typeWeaken) (v x))
        (trans (map-embed S_ h (ρ x)) (cong (embed (types S_ h)) (sym (ext'-typeWeaken ρ x)))))))) M)
  pre-rename g h ρ τ i v (M ∙ T) rewrite i = cong (λ f → ((` guard h ∙ _) · f) ∙ T) (pre-rename g h ρ τ i v M)

  cast-guard : (φ : TypeRename Δ Θ) (g : Guard Γ Ψ) →
    ctxWeaken-ctxRename φ (guard (types (typeExt φ) (types S_ g))) ≡ guard (types S_ (types φ g))
  cast-guard φ here = refl
  cast-guard φ (under g) = cong S_ (cast-guard φ g)

  cast-embed : (φ : TypeRename Δ Θ) (g : Guard Γ Ψ) → ∀ {T} (x : _ ؛ ctxRename (typeExt φ) (ctxWeaken Γ) ∋ T) →
    ctxWeaken-ctxRename φ (embed (types (typeExt φ) (types S_ g)) x) ≡
    embed (types S_ (types φ g)) (ctxWeaken-ctxRename φ x)
  cast-embed φ here x = refl
  cast-embed φ (under {A = A} g) Z rewrite typeWeaken-typeRename φ A = refl
  cast-embed φ (under g) (S x) = cong S_ (cast-embed φ g x)

  pre-types : (φ : TypeRename Δ Θ) (g : Guard Γ Ψ) (M : Δ ؛ Γ ⊢ A) →
    ⊢-typeRename φ (pre g M) ≡ pre (types φ g) (⊢-typeRename φ M)
  pre-types φ g (` x) = cong `_ (map-embed φ g x)
  pre-types φ g (ƛ M) = cong ƛ_ (pre-types φ (under g) M)
  pre-types φ g (M · N) rewrite map-guard φ g =
    cong₂ (λ f x → (` guard (types φ g) ∙ _) · f · x) (pre-types φ g M) (pre-types φ g N)
  pre-types φ g (Λ M) = cong Λ_ (trans (cong (rename (ctxWeaken-ctxRename φ)) (pre-types (typeExt φ) (types S_ g) M))
    (pre-rename _ _ (ctxWeaken-ctxRename φ) (ctxWeaken-ctxRename φ) (cast-guard φ g) (cast-embed φ g) _))
  pre-types φ g (_∙_ {A = U} M T) with typeRename φ (U [ T ]ₜ) | typeRename-[]ₜ φ U T
  ... | _ | refl rewrite map-guard φ g = cong (λ f → ((` guard (types φ g) ∙ _) · f) ∙ typeRename φ T) (pre-types φ g M)

  pre-subst : (g : Guard Γ Ψ) (h : Guard Γ′ Ψ′) (σ : Subst Δ Γ Γ′) (τ : Subst Δ Ψ Ψ′) →
    τ (guard g) ≡ ` guard h → (∀ {T} (x : Δ ؛ Γ ∋ T) → τ (embed g x) ≡ pre h (σ x)) →
    (M : Δ ؛ Γ ⊢ A) → subst τ (pre g M) ≡ pre h (subst σ M)
  pre-subst g h σ τ i v (` x) = v x
  pre-subst g h σ τ i v (ƛ M) = cong ƛ_ (pre-subst (under g) (under h) (exts σ) (exts τ)
    (cong (rename S_) i) (λ { Z → refl ; (S x) → trans (cong (rename S_) (v x))
      (pre-rename h (under h) S_ S_ refl (λ _ → refl) (σ x)) }) M)
  pre-subst g h σ τ i v (M · N) rewrite i =
    cong₂ (λ f x → (` guard h ∙ _) · f · x) (pre-subst g h σ τ i v M) (pre-subst g h σ τ i v N)
  pre-subst g h σ τ i v (Λ M) = cong Λ_ (pre-subst (types S_ g) (types S_ h) (exts' σ) (exts' τ)
    (trans (cong (exts' τ) (sym (map-guard S_ g))) (trans (exts'-typeWeaken τ (guard g))
      (trans (cong (⊢-typeRename S_) i) (cong `_ (map-guard S_ h)))))
    (all-weakened _ (λ x → trans (cong (exts' τ) (sym (map-embed S_ g x)))
      (trans (exts'-typeWeaken τ (embed g x)) (trans (cong (⊢-typeRename S_) (v x))
        (trans (pre-types S_ h (σ x)) (cong (pre (types S_ h)) (sym (exts'-typeWeaken σ x)))))))) M)
  pre-subst g h σ τ i v (M ∙ T) rewrite i = cong (λ f → ((` guard h ∙ _) · f) ∙ T) (pre-subst g h σ τ i v M)

  pre-here : (M : Δ ؛ Γ ⊢ A) → `prequote M ≡ pre here M
  pre-here (` x) = refl
  pre-here (ƛ M) = cong ƛ_ (trans (cong (rename swapCtx) (pre-here M))
    (trans (pre-rename here (under here) id swapCtx refl (λ { Z → refl ; (S _) → refl }) M)
      (cong (pre (under here)) (rename-id M))))
  pre-here (M · N) = cong₂ (λ f x → (` Z ∙ _) · f · x) (pre-here M) (pre-here N)
  pre-here (Λ M) = cong Λ_ (pre-here M)
  pre-here (M ∙ T) = cong (λ f → ((` Z ∙ _) · f) ∙ T) (pre-here M)

  subst-prequote : (σ : Subst Δ Γ Γ′) (M : Δ ؛ Γ ⊢ A) →
    subst (with-guard (λ x → `prequote (σ x))) (`prequote M) ≡ `prequote (subst σ M)
  subst-prequote σ M = trans (cong (subst (with-guard (λ x → `prequote (σ x)))) (pre-here M))
    (trans (pre-subst here here σ (with-guard (λ x → `prequote (σ x))) refl (λ x → pre-here (σ x)) M)
      (sym (pre-here (subst σ M))))

-- Substitution on quotations computes the literal code of the substituted
-- term, including any β-redexes introduced in its payload.
modal-subst-quote : (σ : Subst Δ Γ Γ′) (M : Δ ؛ Γ ⊢ A) →
  modal-subst (quote-subst σ) (`quote M) —↠ `quote (subst σ M)
modal-subst-quote {Δ = Δ} {Γ = Γ} {Γ′ = Γ′} σ M =
  begin
    modal-subst (quote-subst σ) (`quote M)
  —↠⟨ ƛ-cong (Var.apply-variable entries Z (`prequote M) (with-guard entries) refl (λ _ → refl)) ⟩
    ƛ subst (with-guard entries) (`prequote M)
  —↠⟨ ƛ-cong (Var.subst-opens (with-guard entries) (with-guard bodies) opens (`prequote M)) ⟩
    ƛ subst (with-guard bodies) (`prequote M)
  ≡⟨ cong ƛ_ (subst-prequote σ M) ⟩
    `quote (subst σ M)
  ∎
  where
    open —↠-Reasoning
    entries bodies : Subst Δ Γ (Γ′ , `Id)
    entries x = rename S_ (quote-subst σ (∋-map □_ x)) · ` Z
    bodies = λ x → `prequote (σ x)
    entry : ∀ {T} (x : _ ؛ _ ∋ T) → entries x Var.OpensTo bodies x
    entry x rewrite lookup-quote σ x = Var.open-at-fresh (`prequote (σ x))
    opens : ∀ {T} (x : _ ؛ _ ∋ T) → with-guard entries x Var.OpensTo with-guard bodies x
    opens Z = Var.same _
    opens (S x) = entry x

`splice-quote : (M : Δ ؛ Γ , A ⊢ B) (N : Δ ؛ Γ ⊢ A) →
  `splice · `quote (ƛ M) · `quote N —↠ `quote (M [ N ])
`splice-quote M N =
  begin
    `splice · f · q
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ ƛ (rename S_ (rename S_ f) · ` Z) · (` S Z · ` Z)) · q
  —→⟨ β-ƛ ⟩
    ƛ (subst (exts (Z↦ q)) (rename S_ (rename S_ f)) · ` Z) · (rename S_ q · ` Z)
  ≡⟨ cong (λ t → ƛ (t · ` Z) · (rename S_ q · ` Z)) (drop-argument q f) ⟩
    ƛ (rename S_ f · ` Z) · (rename S_ q · ` Z)
  —↠⟨ ƛ-cong (·-congₗ (open-`quote (ƛ M))) ⟩
    ƛ (`prequote (ƛ M)) · (rename S_ q · ` Z)
  —↠⟨ ƛ-cong (·-congᵣ (open-`quote N)) ⟩
    ƛ (ƛ rename swapCtx (`prequote M)) · `prequote N
  —→⟨ ξ-ƛ β-ƛ ⟩
    ƛ ((rename swapCtx (`prequote M)) [ `prequote N ])
  ≡⟨ cong ƛ_ (sym (subst-∘ (Z↦ (`prequote N)) swapCtx (`prequote M))) ⟩
    ƛ subst (Z↦ (`prequote N) ∘ swapCtx) (`prequote M)
  ≡⟨ cong ƛ_ (subst-cong (λ { Z → refl ; (S Z) → refl ; (S (S _)) → refl }) (`prequote M)) ⟩
    ƛ subst (with-guard (λ x → `prequote (Z↦ N x))) (`prequote M)
  ≡⟨ cong ƛ_ (subst-prequote (Z↦ N) M) ⟩
    `quote (M [ N ])
  ∎
  where
    open —↠-Reasoning
    f = `quote (ƛ M)
    q = `quote N

-- To place the substituted program under a second S4 box, duplicate the
-- resulting quotation. This inserts both quotation guards around M[σ].
modal-subst-quote² : (σ : Subst Δ Γ Γ′) (M : Δ ؛ Γ ⊢ A) →
  `4 · modal-subst (quote-subst σ) (`quote M) —↠ `quote (`quote (subst σ M))
modal-subst-quote² σ M = —↠-trans (·-congᵣ (modal-subst-quote σ M)) (`4-`quote (subst σ M))
