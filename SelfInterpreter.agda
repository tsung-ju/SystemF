module SelfInterpreter where

open import Relation.Binary.PropositionalEquality as P using (_≡_; module ≡-Reasoning)
open import Function
open import SystemF

`Id : ∀ {Δ} → Type Δ
`Id = `∀ (` Z ⇒ ` Z)

□_ : ∀ {Δ} → Type Δ → Type Δ
□ A = `Id ⇒ A

swapCtx : ∀ {Δ Γ B C} → Rename Δ (Γ , B , C) (Γ , C , B)
swapCtx Z = S Z
swapCtx (S Z) = Z
swapCtx (S S x) = (S S x)

`prequote
  : ∀ {Δ Γ A}
  → Δ ؛ Γ ⊢ A
    ------------------------------
  → Δ ؛ Γ , `∀ ((` Z) ⇒ (` Z)) ⊢ A
`prequote {A} (` x) = ` (S x)
`prequote (ƛ M) = ƛ rename swapCtx (`prequote M)
`prequote (_·_ {A = A} {B = B} M N) = ((` Z) ∙ (A ⇒ B)) · `prequote M · `prequote N
`prequote (Λ M) = Λ `prequote M
`prequote (_∙_ {A = A} M B) = (((` Z) ∙ (`∀ A)) · (`prequote M)) ∙ B

`quote
  : ∀ {Δ Γ A}
  → Δ ؛ Γ ⊢ A
    -----------
  → Δ ؛ Γ ⊢ □ A
`quote M = ƛ `prequote M

`id : ∀ {Δ Γ} → Δ ؛ Γ ⊢ `Id
`id = Λ (ƛ ` Z)

`unquote : ∀ {Δ Γ A} → Δ ؛ Γ ⊢ □ A ⇒ A
`unquote = ƛ ` Z · `id

-- M : A
--   prequote ((x A) (prequote M))
-- = y (A ⇒ A) (prequote (x A)) (prequote (prequote M))
-- = y (A ⇒ A) (y (∀ X. X ⇒ X) x A) (prequote (prequote M))
--   prequote_y (prequote_x (M N))
-- = prequote_y (((x A) (prequote_x M)) (prequote_x N))
-- = y A (prequote_y ((x A) (prequote_x M))) (prequote_y (prequote_x N))
-- = y A (y (A ⇒ A) (y (∀ X. X ⇒ X) x A) (prequote_y (prequote_x M))) (prequote_y (prequote_x N))
-- = (x A (prequote_x M) (prequote_x N)) [x := Λ A. ƛ e. y A (y (A ⇒ A) (y (∀ X. X ⇒ X) x A) e)]
-- = prequote_x (M N) [x := Λ A. ƛ e. y A (y (A ⇒ A) (y (∀ X. X ⇒ X) x A) e)]

-- The two variables used by the quotation of an application may sit
-- anywhere in the ambient context, including underneath a binder.
`id₂-at : ∀ {Δ Γ} → Δ ؛ Γ ∋ `Id → Δ ؛ Γ ∋ `Id → Δ ؛ Γ ⊢ `Id
`id₂-at x y = Λ (ƛ (x' ∙ ` Z ·
  (x' ∙ (` Z ⇒ ` Z) · ((x' ∙ `Id · y') ∙ ` Z) · ` Z)))
  where
    x' = ` S (∋-map typeWeaken x)
    y' = ` S (∋-map typeWeaken y)

`id₂ : ∀ {Δ Γ} → Δ ؛ Γ , `Id , `Id ⊢ `Id
`id₂ = `id₂-at (S Z) Z

`4 : ∀ {Δ Γ A} → Δ ؛ Γ ⊢ □ A ⇒ □ (□ A)
`4 = ƛ ƛ ƛ (` S S Z) · `id₂

-- K = λf. λx. λid. id [A → B] (f id) (x id)
`K : ∀ {Δ Γ A B} → Δ ؛ Γ ⊢ □ (A ⇒ B) ⇒ □ A ⇒ □ B
`K {A = A} {B = B} = ƛ ƛ ƛ (` Z ∙ (A ⇒ B)) · (` S S Z · ` Z) · (` S Z · ` Z)

-- Properties {{{

rename-preserves-normal
  : ∀ {Δ Γ Γ' A} {M : Δ ؛ Γ ⊢ A}
  → (ρ : ∀ {A} → Δ ؛ Γ ∋ A → Δ ؛ Γ' ∋ A)
  → Normal M
  → Normal (rename ρ M)

rename-preserves-neutral-·
  : ∀ {Δ Γ Γ' A} {M : Δ ؛ Γ ⊢ A}
  → (ρ : ∀ {A} → Δ ؛ Γ ∋ A → Δ ؛ Γ' ∋ A)
  → Neutral-· M
  → Neutral-· (rename ρ M)

rename-preserves-neutral-∙
  : ∀ {Δ Γ Γ' A} {M : Δ ؛ Γ ⊢ A}
  → (ρ : ∀ {A} → Δ ؛ Γ ∋ A → Δ ؛ Γ' ∋ A)
  → Neutral-∙ M
  → Neutral-∙ (rename ρ M)

rename-preserves-neutral-·∙
  : ∀ {Δ Γ Γ' A} {M : Δ ؛ Γ ⊢ A}
  → (ρ : ∀ {A} → Δ ؛ Γ ∋ A → Δ ؛ Γ' ∋ A)
  → Neutral-·∙ M
  → Neutral-·∙ (rename ρ M)

rename-preserves-normal ρ (′ M) = ′ rename-preserves-neutral-· ρ M
rename-preserves-normal ρ (″ M) = ″ rename-preserves-neutral-∙ ρ M
rename-preserves-neutral-· ρ (″ M) = ″ rename-preserves-neutral-·∙ ρ M
rename-preserves-neutral-· ρ (Λ M) = Λ rename-preserves-normal (ext' ρ) M
rename-preserves-neutral-∙ ρ (′ M) = ′ rename-preserves-neutral-·∙ ρ M
rename-preserves-neutral-∙ ρ (ƛ M) = ƛ rename-preserves-normal (ext ρ) M
rename-preserves-neutral-·∙ ρ (` x) = ` ρ x
rename-preserves-neutral-·∙ ρ (M · N) = rename-preserves-neutral-· ρ M · rename-preserves-normal ρ N
rename-preserves-neutral-·∙ ρ (M ∙ B) = rename-preserves-neutral-∙ ρ M ∙ B

normal-`prequote : ∀ {Δ Γ A} → (M : Δ ؛ Γ ⊢ A) → Normal (`prequote M)
normal-`prequote (` x) = ‴ ` S x
normal-`prequote (ƛ M) = ″ ƛ rename-preserves-normal swapCtx (normal-`prequote M)
normal-`prequote (M · N) = ‴ (″ (″ (′ ` Z) ∙ _) · normal-`prequote M) · normal-`prequote N
normal-`prequote (Λ M) = ′ Λ (normal-`prequote M)
normal-`prequote (M ∙ B) = ‴ (′ (″ (′ ` Z) ∙ _) · normal-`prequote M) ∙ B

normal-`quote :  ∀ {Δ Γ A} → (M : Δ ؛ Γ ⊢ A) → Normal (`quote M)
normal-`quote M = ″ (ƛ normal-`prequote M)

`id-∙-· : ∀ {Δ Γ} → (A : Type Δ) → (M : Δ ؛ Γ ⊢ A) → (`id ∙ A) · M —↠ M
`id-∙-· {Γ = Γ} A M =
  begin
    (`id ∙ A) · M
  —→⟨ ξ-·ₗ β-Λ ⟩
    (ƛ ` Z) · M
  —→⟨ β-ƛ ⟩
    M
  ∎
  where open —↠-Reasoning

`prequote-[`id] : ∀ {Δ Γ A} → (M : Δ ؛ Γ ⊢ A) → `prequote M [ `id ] —↠ M

`prequote-[`id] (` x) = ` x ∎
  where open —↠-Reasoning

`prequote-[`id] {Δ} {Γ} (ƛ_ {A = A} {B = B} M) =
  begin
    (`prequote (ƛ M)) [ `id ]
  ≡⟨ P.refl ⟩
    ƛ subst (exts (Z↦ `id)) (rename swapCtx (`prequote M))
  ≡⟨ P.sym (P.cong ƛ_ (subst-∘ (exts (Z↦ `id)) swapCtx (`prequote M))) ⟩
    ƛ subst (λ {A} x → (exts (Z↦ `id) {A} (swapCtx {A = A} x))) (`prequote M)
  ≡⟨ P.cong ƛ_ (subst-cong lemma (`prequote M)) ⟩
    ƛ subst (Z↦ `id) (`prequote M)
  —↠⟨ ƛ-cong (`prequote-[`id] M) ⟩
    ƛ M
  ∎
  where
    open —↠-Reasoning

    lemma : ∀ {Γ B} → ∀ {A} → exts {Γ' = Γ} (Z↦ `id) {A} ∘ swapCtx {B = B} {A = A} ≗ Z↦ `id {A}
    lemma Z = P.refl
    lemma (S Z) = P.refl
    lemma (S (S x)) = P.refl

`prequote-[`id] (_·_ {A = A} {B = B} M N) =
  begin
    (`prequote (M · N)) [ `id ]
  —↠⟨ _ ∎ ⟩
    (`id ∙ (A ⇒ B)) · (`prequote M [ Λ ƛ ` Z ]) · (`prequote N [ Λ ƛ ` Z ])
  —↠⟨ ·-congᵣ (`prequote-[`id] N) ⟩
    (`id ∙ (A ⇒ B)) · (`prequote M [ Λ ƛ ` Z ]) · N
  —↠⟨ ·-congₗ (·-congᵣ (`prequote-[`id] M)) ⟩
    (`id ∙ (A ⇒ B)) · M · N
  —↠⟨ ·-congₗ (`id-∙-· (A ⇒ B) M) ⟩
    M · N
  ∎
  where open —↠-Reasoning

`prequote-[`id] (Λ M) =
  begin
    (`prequote (Λ M)) [ `id ]
  ≡⟨ P.cong Λ_ (subst-cong lemma (`prequote M)) ⟩
    Λ (`prequote M [ `id ])
  —↠⟨ Λ-cong (`prequote-[`id] M) ⟩
    Λ M
  ∎
  where
    open —↠-Reasoning

    lemma : ∀ {Δ Γ} → ∀ {A} → exts' (Z↦ (`id {Δ = Δ} {Γ = Γ})) {A} ≗ Z↦ `id {A}
    lemma {Γ = Γ} Z = P.refl
    lemma {Γ = Γ} (S x) = exts'-` x

`prequote-[`id] (M ∙ B) =
  begin
    (`prequote (M  ∙ B)) [ `id ]
  —↠⟨ _ ∎ ⟩
    ((`id ∙ (`∀ _)) · (`prequote M) [ `id ]) ∙ B
  —↠⟨ ∙-congₗ (`id-∙-· (`∀ _) (`prequote M [ `id ])) ⟩
    ((`prequote M) [ `id ]) ∙ B
  —↠⟨ ∙-congₗ (`prequote-[`id] M) ⟩
    M ∙ B
  ∎
  where open —↠-Reasoning

`unquote-`quote :  ∀ {Δ Γ A} → (M : Δ ؛ Γ ⊢ A) → `unquote · (`quote M) —↠ M
`unquote-`quote M =
  begin
    `unquote · (`quote M)
  —→⟨ β-ƛ ⟩
    `quote M · `id
  —→⟨ β-ƛ ⟩
    `prequote M [ `id ]
  —↠⟨ `prequote-[`id] M ⟩
    M
  ∎
  where open —↠-Reasoning

ext'-ext-Id
  : ∀ {Δ Γ Γ'} (ρ : Rename Δ Γ Γ')
  → ∀ {A} → ext' (ext {B = `Id} ρ) {A} ≗ ext (ext' ρ)
ext'-ext-Id ρ Z = P.refl
ext'-ext-Id ρ (S x) = ext'-S-∘ ρ x

`prequote-rename : ∀ {Δ Γ Γ' A} → (ρ : Rename Δ Γ Γ') → (M : Δ ؛ Γ ⊢ A) → `prequote (rename ρ M) ≡ rename (ext ρ) (`prequote M)
`prequote-rename ρ (` x) = P.refl
`prequote-rename ρ (ƛ M) = P.cong ƛ_ (
  begin
    rename swapCtx (`prequote (rename (ext ρ) M))
  ≡⟨ P.cong (rename swapCtx) (`prequote-rename (ext ρ) M) ⟩
    rename swapCtx (rename (ext (ext ρ)) (`prequote M))
  ≡⟨ P.sym (rename-∘ swapCtx (ext (ext ρ)) (`prequote M)) ⟩
    rename (swapCtx ∘ ext (ext ρ)) (`prequote M)
  ≡⟨ rename-cong (λ { Z → P.refl ; (S Z) → P.refl ; (S S _) → P.refl }) (`prequote M) ⟩
    rename (ext (ext ρ) ∘ swapCtx) (`prequote M)
  ≡⟨ rename-∘ (ext (ext ρ)) swapCtx (`prequote M) ⟩
    rename (ext (ext ρ)) (rename swapCtx (`prequote M))
  ∎)
  where open ≡-Reasoning
`prequote-rename ρ (_·_ {A = A} {B = B} M N) =
  P.cong₂ (λ M' N' → (` Z ∙ (A ⇒ B)) · M' · N') (`prequote-rename ρ M) (`prequote-rename ρ N)
`prequote-rename ρ (Λ M) = P.cong Λ_
  (P.trans (`prequote-rename (ext' ρ) M)
           (rename-cong (λ x → P.sym (ext'-ext-Id ρ x)) (`prequote M)))
`prequote-rename ρ (_∙_ {A = A} M B) =
  P.cong (λ M' → ((` Z ∙ `∀ A) · M') ∙ B) (`prequote-rename ρ M)

Z↦`id₂ : ∀ {Δ Γ A} → Δ ؛ Γ , `∀ (` Z ⇒ ` Z) ∋ A → Δ ؛ Γ , `∀ (` Z ⇒ ` Z) , `∀ (` Z ⇒ ` Z) ⊢ A
Z↦`id₂ Z     = `id₂
Z↦`id₂ (S x) = ` S S x

instantiate-Id-variable
  : ∀ {Δ Γ} (A : Type Δ) (x : Δ ؛ Γ ∋ `Id)
  → ctxSubst-Z↦ₜ-ctxWeaken A (∋-map (typeSubst (Z↦ₜ A)) (∋-map typeWeaken x)) ≡ x
instantiate-Id-variable A Z = P.refl
instantiate-Id-variable A (S x) = P.cong S_ (instantiate-Id-variable A x)

`id₂-at-∙-·
  : ∀ {Δ Γ} (x y : Δ ؛ Γ ∋ `Id) (A : Type Δ) (M : Δ ؛ Γ ⊢ A)
  → (`id₂-at x y ∙ A) · M —↠
    (` x) ∙ A · ((` x) ∙ (A ⇒ A) · (((` x) ∙ `Id · ` y) ∙ A) · M)
`id₂-at-∙-· x y A M =
  begin
    (`id₂-at x y ∙ A) · M
  —→⟨ ξ-·ₗ β-Λ ⟩
    _ · M
  —→⟨ β-ƛ ⟩
    _
  ≡⟨ P.cong₂ (λ x' y' → (` x') ∙ A · ((` x') ∙ (A ⇒ A) · (((` x') ∙ `Id · ` y') ∙ A) · M))
               (instantiate-Id-variable A x) (instantiate-Id-variable A y) ⟩
    (` x) ∙ A · ((` x) ∙ (A ⇒ A) · (((` x) ∙ `Id · ` y) ∙ A) · M)
  ∎
  where open —↠-Reasoning

`id₂-∙-· : ∀ {Δ Γ} → (A : Type Δ) → (M : Δ ؛ Γ , `Id , `Id ⊢ A) → (`id₂ ∙ A) · M —↠ (` S Z) ∙ A · ((` S Z) ∙ (A ⇒ A) · (((` S Z) ∙ (`∀ (` Z ⇒ ` Z)) · (` Z)) ∙ A) · M)
`id₂-∙-· = `id₂-at-∙-· (S Z) Z

ext'-swapCtx : ∀ {Δ Γ B C A} → ext' (swapCtx {Δ = Δ} {Γ = Γ} {B = B} {C = C}) {A} ≗ swapCtx
ext'-swapCtx Z = P.refl
ext'-swapCtx (S Z) = P.refl
ext'-swapCtx (S S x) =
  begin
    (ext' (λ x → S S x) x)
  ≡⟨ ext'-S-∘ S_ x ⟩
    S (ext' (λ x → S x) x)
  ≡⟨ P.cong S_ (ext'-S-∘ id x) ⟩
    S S (ext' id x)
  ≡⟨ P.cong (λ x → S S x) (ext'-id x) ⟩
    (S S x)
  ∎
  where open ≡-Reasoning

exts'-Z↦`id₂ : ∀ {Δ Γ A} → exts' (Z↦`id₂ {Δ = Δ} {Γ = Γ}) {A} ≗ Z↦`id₂
exts'-Z↦`id₂ Z = P.refl
exts'-Z↦`id₂ (S x) =
  begin
    exts' (λ x → ` S S x) x
  ≡⟨ exts'-`-∘ (λ x → S S x) x ⟩
    ` ext' (λ x → S S x) x
  ≡⟨ P.cong `_ (ext'-S-∘ S_ x) ⟩
    ` S (ext' (λ x → S x) x)
  ≡⟨ P.cong `_ (P.cong S_ (ext'-S-∘ id x)) ⟩
    ` S S (ext' id x)
  ≡⟨ P.cong `_ (P.cong (λ x → S S x) (ext'-id x)) ⟩
    ` S S x
  ∎
  where open ≡-Reasoning

quoteSubst : ∀ {Δ Γ Γ'} → Rename Δ (Γ , `Id , `Id) Γ' → Subst Δ (Γ , `Id) Γ'
quoteSubst ρ Z = `id₂-at (ρ Z) (ρ (S Z))
quoteSubst ρ (S x) = ` ρ (S S x)

quote-under-ƛ
  : ∀ {Δ Γ Γ' A}
  → Rename Δ (Γ , `Id , `Id) Γ'
  → Rename Δ (Γ , A , `Id , `Id) (Γ' , A)
quote-under-ƛ ρ = ext ρ ∘ swapCtx ∘ ext swapCtx

rename-id₂-at
  : ∀ {Δ Γ Γ'} (ρ : Rename Δ Γ Γ') (x y : Δ ؛ Γ ∋ `Id)
  → rename ρ (`id₂-at x y) ≡ `id₂-at (ρ x) (ρ y)
rename-id₂-at ρ x y rewrite ext'-typeWeaken ρ x | ext'-typeWeaken ρ y = P.refl

weaken-under-Λ : ∀ {Δ Γ} (z : Δ ؛ Γ ∋ `Id) →
  ctxWeaken-ctxRename S_ (∋-map (typeRename (typeExt S_)) (∋-map typeWeaken z))
  ≡ ∋-map typeWeaken (∋-map typeWeaken z)
weaken-under-Λ Z = P.refl
weaken-under-Λ (S z) = P.cong S_ (weaken-under-Λ z)

weaken-id₂-at
  : ∀ {Δ Γ} (x y : Δ ؛ Γ ∋ `Id)
  → ⊢-typeRename S_ (`id₂-at x y) ≡ `id₂-at (∋-map typeWeaken x) (∋-map typeWeaken y)
weaken-id₂-at x y rewrite weaken-under-Λ x | weaken-under-Λ y = P.refl

quoteSubst-ƛ
  : ∀ {Δ Γ Γ' A} (ρ : Rename Δ (Γ , `Id , `Id) Γ')
  → ∀ {B} → exts (quoteSubst ρ) ∘ swapCtx {B = A} {A = B} ≗ quoteSubst (quote-under-ƛ ρ)
quoteSubst-ƛ ρ Z = rename-id₂-at S_ (ρ Z) (ρ (S Z))
quoteSubst-ƛ ρ (S Z) = P.refl
quoteSubst-ƛ ρ (S S x) = P.refl

quoteSubst-Λ
  : ∀ {Δ Γ Γ'} (ρ : Rename Δ (Γ , `Id , `Id) Γ')
  → ∀ {A} → exts' (quoteSubst ρ) {A} ≗ quoteSubst (ext' ρ)
quoteSubst-Λ ρ Z = weaken-id₂-at (ρ Z) (ρ (S Z))
quoteSubst-Λ ρ (S x) = exts'-`-∘ (λ y → ρ (S S y)) x

double-prequote-ƛ
  : ∀ {Δ Γ Γ' A B} (ρ : Rename Δ (Γ , `Id , `Id) Γ') (M : Δ ؛ Γ , A ⊢ B)
  → rename ρ (`prequote (`prequote (ƛ M))) ≡ ƛ rename (quote-under-ƛ ρ) (`prequote (`prequote M))
double-prequote-ƛ ρ M = P.cong ƛ_ (
  begin
    rename (ext ρ) (rename swapCtx (`prequote (rename swapCtx (`prequote M))))
  ≡⟨ P.cong (λ N → rename (ext ρ) (rename swapCtx N)) (`prequote-rename swapCtx (`prequote M)) ⟩
    rename (ext ρ) (rename swapCtx (rename (ext swapCtx) (`prequote (`prequote M))))
  ≡⟨ P.cong (rename (ext ρ)) (P.sym (rename-∘ swapCtx (ext swapCtx) (`prequote (`prequote M)))) ⟩
    rename (ext ρ) (rename (swapCtx ∘ ext swapCtx) (`prequote (`prequote M)))
  ≡⟨ P.sym (rename-∘ (ext ρ) (swapCtx ∘ ext swapCtx) (`prequote (`prequote M))) ⟩
    rename (quote-under-ƛ ρ) (`prequote (`prequote M))
  ∎)
  where open ≡-Reasoning

substitute-id₂
  : ∀ {Δ Γ A} (N : Δ ؛ Γ , `Id ⊢ A)
  → rename (ext S_) (rename (ext S_) N) [ `id₂ ] ≡ subst Z↦`id₂ N
substitute-id₂ N =
  begin
    subst (Z↦ `id₂) (rename (ext S_) (rename (ext S_) N))
  ≡⟨ P.sym (subst-∘ (Z↦ `id₂) (ext S_) (rename (ext S_) N)) ⟩
    subst (Z↦ `id₂ ∘ ext S_) (rename (ext S_) N)
  ≡⟨ P.sym (subst-∘ (Z↦ `id₂ ∘ ext S_) (ext S_) N) ⟩
    subst (Z↦ `id₂ ∘ ext S_ ∘ ext S_) N
  ≡⟨ subst-cong (λ { Z → P.refl ; (S _) → P.refl }) N ⟩
    subst Z↦`id₂ N
  ∎
  where open ≡-Reasoning

prequote-reduces
  : ∀ {Δ Γ Γ' A} (ρ : Rename Δ (Γ , `Id , `Id) Γ') (M : Δ ؛ Γ ⊢ A)
  → subst (quoteSubst ρ) (`prequote M) —↠ rename ρ (`prequote (`prequote M))
prequote-reduces ρ (` x) = _ ∎
  where open —↠-Reasoning
prequote-reduces ρ (ƛ M) =
  begin
    subst (quoteSubst ρ) (`prequote (ƛ M))
  ≡⟨ P.cong ƛ_ (P.sym (subst-∘ (exts (quoteSubst ρ)) swapCtx (`prequote M))) ⟩
    ƛ subst (exts (quoteSubst ρ) ∘ swapCtx) (`prequote M)
  ≡⟨ P.cong ƛ_ (subst-cong (quoteSubst-ƛ ρ) (`prequote M)) ⟩
    ƛ subst (quoteSubst (quote-under-ƛ ρ)) (`prequote M)
  —↠⟨ ƛ-cong (prequote-reduces (quote-under-ƛ ρ) M) ⟩
    ƛ rename (quote-under-ƛ ρ) (`prequote (`prequote M))
  ≡⟨ P.sym (double-prequote-ƛ ρ M) ⟩
    rename ρ (`prequote (`prequote (ƛ M)))
  ∎
  where open —↠-Reasoning
prequote-reduces ρ (_·_ {A = A} {B = B} M N) =
  begin
    subst (quoteSubst ρ) (`prequote (M · N))
  —↠⟨ ·-congₗ (·-congᵣ (prequote-reduces ρ M)) ⟩
    _
  —↠⟨ ·-congᵣ (prequote-reduces ρ N) ⟩
    _
  —↠⟨ ·-congₗ (`id₂-at-∙-· (ρ Z) (ρ (S Z)) (A ⇒ B) _) ⟩
    rename ρ (`prequote (`prequote (M · N)))
  ∎
  where open —↠-Reasoning
prequote-reduces ρ (Λ M) =
  begin
    subst (quoteSubst ρ) (`prequote (Λ M))
  ≡⟨ P.cong Λ_ (subst-cong (quoteSubst-Λ ρ) (`prequote M)) ⟩
    Λ subst (quoteSubst (ext' ρ)) (`prequote M)
  —↠⟨ Λ-cong (prequote-reduces (ext' ρ) M) ⟩
    rename ρ (`prequote (`prequote (Λ M)))
  ∎
  where open —↠-Reasoning
prequote-reduces ρ (_∙_ {A = A} M B) =
  begin
    subst (quoteSubst ρ) (`prequote (M ∙ B))
  —↠⟨ ∙-congₗ (·-congᵣ (prequote-reduces ρ M)) ⟩
    _
  —↠⟨ ∙-congₗ (`id₂-at-∙-· (ρ Z) (ρ (S Z)) (`∀ A) _) ⟩
    rename ρ (`prequote (`prequote (M ∙ B)))
  ∎
  where open —↠-Reasoning

`prequote-[`id₂] : ∀ {Δ Γ A} → (M : Δ ؛ Γ ⊢ A) → subst Z↦`id₂ (`prequote M) —↠ rename swapCtx (`prequote (`prequote M))
`prequote-[`id₂] M =
  begin
    subst Z↦`id₂ (`prequote M)
  ≡⟨ subst-cong (λ { Z → P.refl ; (S _) → P.refl }) (`prequote M) ⟩
    subst (quoteSubst swapCtx) (`prequote M)
  —↠⟨ prequote-reduces swapCtx M ⟩
    rename swapCtx (`prequote (`prequote M))
  ∎
  where open —↠-Reasoning

`4-`quote : ∀ {Δ Γ A} → (M : Δ ؛ Γ ⊢ A) → `4 · `quote M —↠ `quote (`quote M)
`4-`quote M =
  begin
    `4 · `quote M
  —→⟨ β-ƛ ⟩
    ƛ ƛ rename S_ (rename S_ (`quote M)) · `id₂
  —→⟨ ξ-ƛ (ξ-ƛ β-ƛ) ⟩
    ƛ ƛ rename (ext S_) (rename (ext S_) (`prequote M)) [ `id₂ ]
  ≡⟨ P.cong ƛ_ (P.cong ƛ_ (substitute-id₂ (`prequote M))) ⟩
    ƛ ƛ subst Z↦`id₂ (`prequote M)
  —↠⟨ ƛ-cong (ƛ-cong (`prequote-[`id₂] M)) ⟩
    ƛ ƛ rename swapCtx (`prequote (`prequote M))
  ≡⟨ P.refl ⟩
    `quote (`quote M)
  ∎
  where open —↠-Reasoning

-- Substituting the second argument of K drops its binder beneath the
-- quotation variable. The first argument stays weakened by that variable.
drop-argument : ∀ {Δ Γ A B C} (N : Δ ؛ Γ ⊢ A) (M : Δ ؛ Γ ⊢ B)
  → subst (exts {B = C} (Z↦ N)) (rename S_ (rename S_ M)) ≡ rename S_ M
drop-argument {C = C} N M =
  begin
    subst σ (rename S_ (rename S_ M))
  ≡⟨ P.sym (subst-∘ σ S_ (rename S_ M)) ⟩
    subst (σ ∘ S_) (rename S_ M)
  ≡⟨ P.sym (subst-∘ (σ ∘ S_) S_ M) ⟩
    subst (λ x → ` S x) M
  ≡⟨ subst-∘ `_ S_ M ⟩
    subst `_ (rename S_ M)
  ≡⟨ subst-` (rename S_ M) ⟩
    rename S_ M
  ∎
  where
    open ≡-Reasoning
    σ = exts {B = C} (Z↦ N)

-- Apply a quotation to the fresh quotation variable.
open-`quote : ∀ {Δ Γ A} (M : Δ ؛ Γ ⊢ A)
  → rename S_ (`quote M) · ` Z —↠ `prequote M
open-`quote M =
  begin
    rename S_ (`quote M) · ` Z
  —→⟨ β-ƛ ⟩
    rename (ext S_) (`prequote M) [ ` Z ]
  ≡⟨ P.sym (subst-∘ (Z↦ (` Z)) (ext S_) (`prequote M)) ⟩
    subst (Z↦ (` Z) ∘ ext S_) (`prequote M)
  ≡⟨ subst-cong (λ { Z → P.refl ; (S _) → P.refl }) (`prequote M) ⟩
    subst `_ (`prequote M)
  ≡⟨ subst-` (`prequote M) ⟩
    `prequote M
  ∎
  where open —↠-Reasoning

`K-`quote : ∀ {Δ Γ A B} (M : Δ ؛ Γ ⊢ A ⇒ B) (N : Δ ؛ Γ ⊢ A)
  → `K · `quote M · `quote N —↠ `quote (M · N)
`K-`quote {A = A} {B = B} M N =
  begin
    `K · `quote M · `quote N
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ ƛ (` Z ∙ (A ⇒ B)) · (rename S_ (rename S_ (`quote M)) · ` Z) · (` S Z · ` Z)) · `quote N
  —→⟨ β-ƛ ⟩
    _
  ≡⟨ P.cong (λ f → ƛ (` Z ∙ (A ⇒ B)) · (f · ` Z) · (rename S_ (`quote N) · ` Z))
            (drop-argument (`quote N) (`quote M)) ⟩
    ƛ (` Z ∙ (A ⇒ B)) · (rename S_ (`quote M) · ` Z) · (rename S_ (`quote N) · ` Z)
  —↠⟨ ƛ-cong (·-congₗ (·-congᵣ (open-`quote M))) ⟩
    ƛ (` Z ∙ (A ⇒ B)) · `prequote M · (rename S_ (`quote N) · ` Z)
  —↠⟨ ƛ-cong (·-congᵣ (open-`quote N)) ⟩
    `quote (M · N)
  ∎
  where open —↠-Reasoning
-- }}}
