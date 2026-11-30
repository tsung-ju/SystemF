module SelfInterpreter where

open import Relation.Binary.PropositionalEquality as P using (_≡_; module ≡-Reasoning)
open import Function
open import SystemF
open import Structures using (ExplicitQuotation)
open import SystemF.Applicative using (systemF)
open SystemF public using (drop-argument)

variable
  Δ : TypeContext
  Γ Γ' : Context Δ
  A B C : Type Δ

`Id : Type Δ
`Id = `∀ (` Z ⇒ ` Z)

□_ : Type Δ → Type Δ
□ A = `Id ⇒ A

swapCtx : Rename Δ (Γ , B , C) (Γ , C , B)
swapCtx Z = S Z
swapCtx (S Z) = Z
swapCtx (S S x) = (S S x)

`prequote
  : Δ ؛ Γ ⊢ A
    ------------------------------
  → Δ ؛ Γ , `∀ ((` Z) ⇒ (` Z)) ⊢ A
`prequote (` x) = ` (S x)
`prequote (ƛ M) = ƛ rename swapCtx (`prequote M)
`prequote (_·_ {A = A} {B = B} M N) = ((` Z) ∙ (A ⇒ B)) · `prequote M · `prequote N
`prequote (Λ M) = Λ `prequote M
`prequote (_∙_ {A = A} M B) = (((` Z) ∙ (`∀ A)) · (`prequote M)) ∙ B

`quote
  : Δ ؛ Γ ⊢ A
    -----------
  → Δ ؛ Γ ⊢ □ A
`quote M = ƛ `prequote M

`id : Δ ؛ Γ ⊢ `Id
`id = Λ (ƛ ` Z)

`unquote : Δ ؛ Γ ⊢ □ A ⇒ A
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

-- combineId M N = ΛA. λx. M [A] (M [A → A] ((M [Id] N) [A]) x)
`combineId
  : Δ ؛ Γ ⊢ `Id
  → Δ ؛ Γ ⊢ `Id
    -----------
  → Δ ؛ Γ ⊢ `Id
`combineId M N = Λ (ƛ (M' ∙ ` Z · (M' ∙ (` Z ⇒ ` Z) · ((M' ∙ `Id · N') ∙ ` Z) · ` Z)))
  where
    M' = rename S_ (⊢-typeRename S_ M)
    N' = rename S_ (⊢-typeRename S_ N)

-- 4 = λq. λid. λid′. q (combineId id id′)
`4
    ---------------------
  : Δ ؛ Γ ⊢ □ A ⇒ □ (□ A)
`4 = ƛ ƛ ƛ (` S S Z) · `combineId (` S Z) (` Z)

-- K = λf. λx. λid. id [A → B] (f id) (x id)
`K
    -----------------------------
  : Δ ؛ Γ ⊢ □ (A ⇒ B) ⇒ □ A ⇒ □ B
`K {A = A} {B = B} = ƛ ƛ ƛ (` Z ∙ (A ⇒ B)) · (` S S Z · ` Z) · (` S Z · ` Z)

-- Each metavariable x : A has a slot of type □ A in the substitution.
□Ctx : Context Δ → Context Δ
□Ctx = ctxMap □_

BoxSubst : (Δ : TypeContext) → Context Δ → Context Δ → Set
BoxSubst Δ Γ Γ' = Subst Δ (□Ctx Γ) Γ'

-- modal-subst σ q = λi. (q[x := (σ x) i]) i
-- All replacements open at the same fresh i, preserving guards in the payload.
modal-subst
  : BoxSubst Δ Γ Γ'
  → Δ ؛ Γ  ⊢ □ A
    ------------
  → Δ ؛ Γ' ⊢ □ A
modal-subst σ q = ƛ (subst (λ x → rename S_ (σ (∋-map □_ x)) · ` Z) q · ` Z)

-- Quote every entry of an ordinary simultaneous substitution.
quote-subst : Subst Δ Γ Γ' → BoxSubst Δ Γ Γ'
quote-subst {Γ = Γ , _} σ Z = `quote (σ Z)
quote-subst {Γ = Γ , _} σ (S x) = quote-subst (σ ∘ S_) x

-- With one metavariable the open payload can be passed as a quoted abstraction.
-- splice = λf. λq. λi. (f i) (q i)
-- splice ⟨λx. M⟩ ⟨N⟩ ↠ ⟨M[x := N]⟩
`splice : Δ ؛ Γ ⊢ □ (A ⇒ B) ⇒ □ A ⇒ □ B
`splice = ƛ ƛ ƛ ((` S S Z · ` Z) · (` S Z · ` Z))

-- Properties {{{

rename-preserves-normal
  : {M : Δ ؛ Γ ⊢ A}
  → (ρ : Rename Δ Γ Γ')
  → Normal M
  → Normal (rename ρ M)

rename-preserves-neutral-·
  : {M : Δ ؛ Γ ⊢ A}
  → (ρ : Rename Δ Γ Γ')
  → Neutral-· M
  → Neutral-· (rename ρ M)

rename-preserves-neutral-∙
  : {M : Δ ؛ Γ ⊢ A}
  → (ρ : Rename Δ Γ Γ')
  → Neutral-∙ M
  → Neutral-∙ (rename ρ M)

rename-preserves-neutral-·∙
  : {M : Δ ؛ Γ ⊢ A}
  → (ρ : Rename Δ Γ Γ')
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

normal-`prequote : (M : Δ ؛ Γ ⊢ A) → Normal (`prequote M)
normal-`prequote (` x) = ‴ ` S x
normal-`prequote (ƛ M) = ″ ƛ rename-preserves-normal swapCtx (normal-`prequote M)
normal-`prequote (M · N) = ‴ (″ (″ (′ ` Z) ∙ _) · normal-`prequote M) · normal-`prequote N
normal-`prequote (Λ M) = ′ Λ (normal-`prequote M)
normal-`prequote (M ∙ B) = ‴ (′ (″ (′ ` Z) ∙ _) · normal-`prequote M) ∙ B

normal-`quote : (M : Δ ؛ Γ ⊢ A) → Normal (`quote M)
normal-`quote M = ″ (ƛ normal-`prequote M)

`id-∙-· : (A : Type Δ) → (M : Δ ؛ Γ ⊢ A) → (`id ∙ A) · M —↠ M
`id-∙-· A M =
  begin
    (`id ∙ A) · M
  —→⟨ ξ-·ₗ β-Λ ⟩
    (ƛ ` Z) · M
  —→⟨ β-ƛ ⟩
    M
  ∎
  where open —↠-Reasoning

private
  prequote-ƛ-[id] : (M : Δ ؛ Γ , A ⊢ B) → `prequote (ƛ M) [ `id ] ≡ ƛ (`prequote M [ `id ])
  prequote-ƛ-[id] M =
    begin
      (`prequote (ƛ M)) [ `id ]
    ≡⟨ P.refl ⟩
      ƛ subst (exts (Z↦ `id)) (rename swapCtx (`prequote M))
    ≡⟨ P.sym (P.cong ƛ_ (subst-∘ (exts (Z↦ `id)) swapCtx (`prequote M))) ⟩
      ƛ subst (λ {A} x → (exts (Z↦ `id) {A} (swapCtx {A = A} x))) (`prequote M)
    ≡⟨ P.cong ƛ_ (subst-cong lemma (`prequote M)) ⟩
      ƛ subst (Z↦ `id) (`prequote M)
    ∎
    where
      open ≡-Reasoning

      lemma : exts {Γ' = Γ} (Z↦ `id) {A} ∘ swapCtx {B = B} {A = A} ≗ Z↦ `id {A}
      lemma Z = P.refl
      lemma (S Z) = P.refl
      lemma (S (S x)) = P.refl

  prequote-Λ-[id] : (M : Δ ,· ؛ ctxWeaken Γ ⊢ A) → `prequote (Λ M) [ `id ] ≡ Λ (`prequote M [ `id ])
  prequote-Λ-[id] M =
    begin
      (`prequote (Λ M)) [ `id ]
    ≡⟨ P.cong Λ_ (subst-cong lemma (`prequote M)) ⟩
      Λ (`prequote M [ `id ])
    ∎
    where
      open ≡-Reasoning

      lemma : exts' (Z↦ (`id {Δ = Δ} {Γ = Γ})) {A} ≗ Z↦ `id {A}
      lemma Z = P.refl
      lemma (S x) = exts'-` x

`prequote-[`id] : (M : Δ ؛ Γ ⊢ A) → `prequote M [ `id ] —↠ M

`prequote-[`id] (` x) = ` x ∎
  where open —↠-Reasoning

`prequote-[`id] (ƛ M) =
  begin
    `prequote (ƛ M) [ `id ]
  ≡⟨ prequote-ƛ-[id] M ⟩
    ƛ (`prequote M [ `id ])
  —↠⟨ ƛ-cong (`prequote-[`id] M) ⟩
    ƛ M
  ∎
  where open —↠-Reasoning

`prequote-[`id] (_·_ {A = A} {B = B} M N) =
  begin
    (`prequote (M · N)) [ `id ]
  ≡⟨⟩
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
    `prequote (Λ M) [ `id ]
  ≡⟨ prequote-Λ-[id] M ⟩
    Λ (`prequote M [ `id ])
  —↠⟨ Λ-cong (`prequote-[`id] M) ⟩
    Λ M
  ∎
  where open —↠-Reasoning

`prequote-[`id] (_∙_ {A = A} M B) =
  begin
    (`prequote (M  ∙ B)) [ `id ]
  ≡⟨⟩
    ((`id ∙ (`∀ A)) · (`prequote M) [ `id ]) ∙ B
  —↠⟨ ∙-congₗ (`id-∙-· (`∀ A) (`prequote M [ `id ])) ⟩
    ((`prequote M) [ `id ]) ∙ B
  —↠⟨ ∙-congₗ (`prequote-[`id] M) ⟩
    M ∙ B
  ∎
  where open —↠-Reasoning

`unquote-`quote : (M : Δ ؛ Γ ⊢ A) → `unquote · (`quote M) —↠ M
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

private
  -- A guard i [T] has type T ⇒ T, so removing it preserves the type of its argument.
  data GuardView {Δ : TypeContext} : Type Δ → Set where
    id-instance : ∀ {T} → GuardView (T ⇒ T)
    other : ∀ {T} → GuardView T

  guard-view : (f : Δ ؛ Γ ⊢ A) → GuardView A
  guard-view (_∙_ {A = ` Z ⇒ ` Z} i T) = id-instance
  guard-view _ = other

  -- Prequotation inserts a guard in the function position of each application.
  -- Read that position separately so that source applications survive intact.
  mutual
    recover : Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ A
    recover (` x) = ` x
    recover (ƛ M) = ƛ recover M
    recover (F · M) = recover-head F · recover M
    recover (Λ M) = Λ recover M
    recover (F ∙ T) = recover-head F ∙ T

    recover-head : Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ A
    recover-head (g · F) with guard-view g
    ... | id-instance = recover F
    ... | other = g · F
    recover-head F = F

  recover-prequote : (M : Δ ؛ Γ ⊢ A) → recover (`prequote M [ `id ]) ≡ M
  recover-prequote (` x) = P.refl
  recover-prequote (ƛ M) = P.trans (P.cong recover (prequote-ƛ-[id] M)) (P.cong ƛ_ (recover-prequote M))
  recover-prequote (F · M) = P.cong₂ _·_ (recover-prequote F) (recover-prequote M)
  recover-prequote (Λ M) = P.trans (P.cong recover (prequote-Λ-[id] M)) (P.cong Λ_ (recover-prequote M))
  recover-prequote (F ∙ T) = P.cong (_∙ T) (recover-prequote F)

  ƛ-injective : {M N : Δ ؛ Γ , A ⊢ B} → ƛ M ≡ ƛ N → M ≡ N
  ƛ-injective P.refl = P.refl

quote-injective : (M N : Δ ؛ Γ ⊢ A) → `quote M ≡ `quote N → M ≡ N
quote-injective M N eq =
  begin
    M
  ≡⟨ P.sym (recover-prequote M) ⟩
    recover (`prequote M [ `id ])
  ≡⟨ P.cong (λ body → recover (body [ `id ])) (ƛ-injective eq) ⟩
    recover (`prequote N [ `id ])
  ≡⟨ recover-prequote N ⟩
    N
  ∎
  where open ≡-Reasoning

ext'-ext-Id
  : (ρ : Rename Δ Γ Γ')
  → ext' (ext {B = `Id} ρ) {A} ≗ ext (ext' ρ)
ext'-ext-Id ρ Z = P.refl
ext'-ext-Id ρ (S x) = ext'-S-∘ ρ x

`prequote-rename : (ρ : Rename Δ Γ Γ') → (M : Δ ؛ Γ ⊢ A) → `prequote (rename ρ M) ≡ rename (ext ρ) (`prequote M)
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

Z↦`combineId : Subst Δ (Γ , `Id) (Γ , `Id , `Id)
Z↦`combineId Z     = `combineId (` S Z) (` Z)
Z↦`combineId (S x) = ` S S x

instantiate-Id-variable
  : (A : Type Δ) (x : Δ ؛ Γ ∋ `Id)
  → ctxSubst-Z↦ₜ-ctxWeaken A (∋-map (typeSubst (Z↦ₜ A)) (∋-map typeWeaken x)) ≡ x
instantiate-Id-variable A Z = P.refl
instantiate-Id-variable A (S x) = P.cong S_ (instantiate-Id-variable A x)

`combineId-vars-∙-·
  : (x y : Δ ؛ Γ ∋ `Id) (A : Type Δ) (M : Δ ؛ Γ ⊢ A)
  → (`combineId (` x) (` y) ∙ A) · M —↠
    (` x) ∙ A · ((` x) ∙ (A ⇒ A) · (((` x) ∙ `Id · ` y) ∙ A) · M)
`combineId-vars-∙-· x y A M =
  begin
    (`combineId (` x) (` y) ∙ A) · M
  —→⟨ ξ-·ₗ β-Λ ⟩
    (ƛ (` S x′ ∙ A) · ((` S x′ ∙ (A ⇒ A)) · ((` S x′ ∙ `Id · ` S y′) ∙ A) · ` Z)) · M
  —→⟨ β-ƛ ⟩
    (` x′ ∙ A) · ((` x′ ∙ (A ⇒ A)) · ((` x′ ∙ `Id · ` y′) ∙ A) · M)
  ≡⟨ P.cong₂ (λ x' y' → (` x') ∙ A · ((` x') ∙ (A ⇒ A) · (((` x') ∙ `Id · ` y') ∙ A) · M))
               (instantiate-Id-variable A x) (instantiate-Id-variable A y) ⟩
    (` x) ∙ A · ((` x) ∙ (A ⇒ A) · (((` x) ∙ `Id · ` y) ∙ A) · M)
  ∎
  where
    open —↠-Reasoning
    instantiate = λ x → ctxSubst-Z↦ₜ-ctxWeaken A (∋-map (typeSubst (Z↦ₜ A)) (∋-map typeWeaken x))
    x′ = instantiate x
    y′ = instantiate y

`combineId-∙-· : (A : Type Δ) → (M : Δ ؛ Γ , `Id , `Id ⊢ A) → (`combineId (` S Z) (` Z) ∙ A) · M —↠ (` S Z) ∙ A · ((` S Z) ∙ (A ⇒ A) · (((` S Z) ∙ (`∀ (` Z ⇒ ` Z)) · (` Z)) ∙ A) · M)
`combineId-∙-· = `combineId-vars-∙-· (S Z) Z

ext'-swapCtx : ext' (swapCtx {Δ = Δ} {Γ = Γ} {B = B} {C = C}) {A} ≗ swapCtx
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

exts'-Z↦`combineId : exts' (Z↦`combineId {Δ = Δ} {Γ = Γ}) {A} ≗ Z↦`combineId
exts'-Z↦`combineId Z = P.refl
exts'-Z↦`combineId (S x) =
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

quoteSubst : Rename Δ (Γ , `Id , `Id) Γ' → Subst Δ (Γ , `Id) Γ'
quoteSubst ρ Z = `combineId (` ρ Z) (` ρ (S Z))
quoteSubst ρ (S x) = ` ρ (S S x)

quote-under-ƛ
  : Rename Δ (Γ , `Id , `Id) Γ'
  → Rename Δ (Γ , A , `Id , `Id) (Γ' , A)
quote-under-ƛ ρ = ext ρ ∘ swapCtx ∘ ext swapCtx

rename-combineId-vars
  : (ρ : Rename Δ Γ Γ') (x y : Δ ؛ Γ ∋ `Id)
  → rename ρ (`combineId (` x) (` y)) ≡ `combineId (` ρ x) (` ρ y)
rename-combineId-vars ρ x y rewrite ext'-typeWeaken ρ x | ext'-typeWeaken ρ y = P.refl

weaken-under-Λ : (z : Δ ؛ Γ ∋ `Id) →
  ctxWeaken-ctxRename S_ (∋-map (typeRename (typeExt S_)) (∋-map typeWeaken z))
  ≡ ∋-map typeWeaken (∋-map typeWeaken z)
weaken-under-Λ Z = P.refl
weaken-under-Λ (S z) = P.cong S_ (weaken-under-Λ z)

weaken-combineId-vars
  : (x y : Δ ؛ Γ ∋ `Id)
  → ⊢-typeRename S_ (`combineId (` x) (` y)) ≡ `combineId (` ∋-map typeWeaken x) (` ∋-map typeWeaken y)
weaken-combineId-vars x y rewrite weaken-under-Λ x | weaken-under-Λ y = P.refl

quoteSubst-ƛ
  : (ρ : Rename Δ (Γ , `Id , `Id) Γ')
  → exts (quoteSubst ρ) ∘ swapCtx {B = A} {A = B} ≗ quoteSubst (quote-under-ƛ ρ)
quoteSubst-ƛ ρ Z = rename-combineId-vars S_ (ρ Z) (ρ (S Z))
quoteSubst-ƛ ρ (S Z) = P.refl
quoteSubst-ƛ ρ (S S x) = P.refl

quoteSubst-Λ
  : (ρ : Rename Δ (Γ , `Id , `Id) Γ')
  → exts' (quoteSubst ρ) {A} ≗ quoteSubst (ext' ρ)
quoteSubst-Λ ρ Z = weaken-combineId-vars (ρ Z) (ρ (S Z))
quoteSubst-Λ ρ (S x) = exts'-`-∘ (λ y → ρ (S S y)) x

double-prequote-ƛ
  : (ρ : Rename Δ (Γ , `Id , `Id) Γ') (M : Δ ؛ Γ , A ⊢ B)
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

substitute-combineId
  : (N : Δ ؛ Γ , `Id ⊢ A)
  → rename (ext S_) (rename (ext S_) N) [ `combineId (` S Z) (` Z) ] ≡ subst Z↦`combineId N
substitute-combineId N =
  begin
    subst σ (rename (ext S_) (rename (ext S_) N))
  ≡⟨ P.sym (subst-∘ σ (ext S_) (rename (ext S_) N)) ⟩
    subst (σ ∘ ext S_) (rename (ext S_) N)
  ≡⟨ P.sym (subst-∘ (σ ∘ ext S_) (ext S_) N) ⟩
    subst (σ ∘ ext S_ ∘ ext S_) N
  ≡⟨ subst-cong (λ { Z → P.refl ; (S _) → P.refl }) N ⟩
    subst Z↦`combineId N
  ∎
  where
    open ≡-Reasoning
    σ = Z↦ (`combineId (` S Z) (` Z))

prequote-reduces
  : (ρ : Rename Δ (Γ , `Id , `Id) Γ') (M : Δ ؛ Γ ⊢ A)
  → subst (quoteSubst ρ) (`prequote M) —↠ rename ρ (`prequote (`prequote M))
prequote-reduces ρ (` x) = ` ρ (S S x) ∎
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
    (guard ∙ (A ⇒ B)) · M′ · subst (quoteSubst ρ) (`prequote N)
  —↠⟨ ·-congᵣ (prequote-reduces ρ N) ⟩
    (guard ∙ (A ⇒ B)) · M′ · N′
  —↠⟨ ·-congₗ (`combineId-vars-∙-· (ρ Z) (ρ (S Z)) (A ⇒ B) _) ⟩
    rename ρ (`prequote (`prequote (M · N)))
  ∎
  where
    open —↠-Reasoning
    guard = `combineId (` ρ Z) (` ρ (S Z))
    M′ = rename ρ (`prequote (`prequote M))
    N′ = rename ρ (`prequote (`prequote N))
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
    ((`combineId (` ρ Z) (` ρ (S Z)) ∙ (`∀ A)) · rename ρ (`prequote (`prequote M))) ∙ B
  —↠⟨ ∙-congₗ (`combineId-vars-∙-· (ρ Z) (ρ (S Z)) (`∀ A) _) ⟩
    rename ρ (`prequote (`prequote (M ∙ B)))
  ∎
  where open —↠-Reasoning

`prequote-[`combineId] : (M : Δ ؛ Γ ⊢ A) → subst Z↦`combineId (`prequote M) —↠ rename swapCtx (`prequote (`prequote M))
`prequote-[`combineId] M =
  begin
    subst Z↦`combineId (`prequote M)
  ≡⟨ subst-cong (λ { Z → P.refl ; (S _) → P.refl }) (`prequote M) ⟩
    subst (quoteSubst swapCtx) (`prequote M)
  —↠⟨ prequote-reduces swapCtx M ⟩
    rename swapCtx (`prequote (`prequote M))
  ∎
  where open —↠-Reasoning

`4-`quote : (M : Δ ؛ Γ ⊢ A) → `4 · `quote M —↠ `quote (`quote M)
`4-`quote M =
  begin
    `4 · `quote M
  —→⟨ β-ƛ ⟩
    ƛ ƛ rename S_ (rename S_ (`quote M)) · `combineId (` S Z) (` Z)
  —→⟨ ξ-ƛ (ξ-ƛ β-ƛ) ⟩
    ƛ ƛ rename (ext S_) (rename (ext S_) (`prequote M)) [ `combineId (` S Z) (` Z) ]
  ≡⟨ P.cong ƛ_ (P.cong ƛ_ (substitute-combineId (`prequote M))) ⟩
    ƛ ƛ subst Z↦`combineId (`prequote M)
  —↠⟨ ƛ-cong (ƛ-cong (`prequote-[`combineId] M)) ⟩
    ƛ ƛ rename swapCtx (`prequote (`prequote M))
  ≡⟨ P.refl ⟩
    `quote (`quote M)
  ∎
  where open —↠-Reasoning

-- Apply a quotation to the fresh quotation variable.
open-`quote : (M : Δ ؛ Γ ⊢ A)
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

`K-`quote : (M : Δ ؛ Γ ⊢ A ⇒ B) (N : Δ ؛ Γ ⊢ A)
  → `K · `quote M · `quote N —↠ `quote (M · N)
`K-`quote {A = A} {B = B} M N =
  begin
    `K · `quote M · `quote N
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ ƛ (` Z ∙ (A ⇒ B)) · (rename S_ (rename S_ (`quote M)) · ` Z) · (` S Z · ` Z)) · `quote N
  —→⟨ β-ƛ ⟩
    ƛ (` Z ∙ (A ⇒ B)) · (subst (exts (Z↦ (`quote N))) (rename S_ (rename S_ (`quote M))) · ` Z)
                       · (rename S_ (`quote N) · ` Z)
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

explicitQuotation : ExplicitQuotation systemF
explicitQuotation = record
  { quotation = record
      { Box = □_; ⌜_⌝ = `quote; quote-injective = quote-injective
      ; app-code = `K; app-quote = `K-`quote }
  ; eval-code = `unquote
  ; dup-code = `4
  ; eval-quote = `unquote-`quote
  ; dup-quote = `4-`quote
  }
