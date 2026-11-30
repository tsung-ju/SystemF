module S4.DualContext.SystemF where

open import S4.DualContext.Syntax as Source hiding (rename; subst; _·_; _—↠_)
open import S4.DualContext.Interpretation
open import S4.SystemF public using (Types)
import S4.SystemF as Base
import SystemF as F
import SelfInterpreter as BP
import SelfInterpreter.Substitution as BPS
import SystemF.Product as Product
import SystemF.VariableSubstitution as V
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂; sym; trans)

module Target (types : Types) where
  open Base.Target types public

  module _ where
    open Operators
    open F using (ƛ_; `_; Z; S_; _·_; rename; exts; subst; _[_]; Z↦; _—↠_)
    private variable A B C : Formula

    constant-term : Constant A → F.Closed (ty A)
    constant-term identity = ƛ ` Z
    constant-term unit = BP.`id
    constant-term pair = Product.pack
    constant-term fst = Product.fst
    constant-term snd = Product.snd
    constant-term eval = BP.`unquote
    constant-term dup = BP.`4

    Scoped : F.Context F.∅ → Formula → Set
    Scoped Γ A = F.∅ F.؛ Γ ⊢ ty A

    closed : ∀ {T Γ} → F.Closed T → F.∅ F.؛ Γ ⊢ T
    closed {Γ = F.∅} c = c
    closed {Γ = Γ F., _} c = rename (λ ()) c

    -- Interpret an operator in any ordinary target context. 'under' introduces
    -- one native lambda. 'quoted' splices two names into its fixed lambda template.
    emit : ∀ {Γ} → Op A B C → Scoped Γ A → Scoped Γ B → Scoped Γ C
    emit apply f x = f · x
    emit constant a _ = ƛ rename S_ a
    emit (under o) f g = ƛ emit o (rename S_ f · ` Z) (rename S_ g · ` Z)
    emit (quoted o) q r = BP.`splice · (BP.`splice · closed (BP.`quote (ƛ ƛ emit o (` S Z) (` Z))) · q) · r

  programs : Quoting
  El (base programs) A = F.Closed (ty A)
  lit (base programs) = constant-term
  op (base programs) = emit
  quot programs = BP.`quote

  -- In an open instance the modal environment supplies the named payloads.
  -- letbox generates the ordinary abstraction that accepts a computed box.
  instance-of : ∀ {Δ Γ A} → Env Δ (El (base programs)) → Env Γ (El (base programs)) → Δ ؛ Γ ⊢ A → F.Closed (ty A)
  instance-of = interpret programs (base programs) (λ a → a)

  compile : ∀ {A} → ε ؛ ε ⊢ A → F.Closed (ty A)
  compile = instance-of (λ ()) (λ ())

  private variable A : Formula

  -- A uniform tracker for Δ ؛ Γ accepts a box for each modal variable,
  -- followed by a realizer for each ordinary variable, in declaration order.
  arrows : (Formula → Formula) → Ctx → Formula → Formula
  arrows F ε B = B
  arrows F (Γ , A) B = arrows F Γ (F A ⇒ B)

  ordinary-lambdas : ∀ {Δ} Γ → Δ ؛ Γ ⊢ A → Δ ؛ ε ⊢ arrows (λ X → X) Γ A
  ordinary-lambdas ε t = t
  ordinary-lambdas (Γ , A) t = ordinary-lambdas Γ (lam t)

  -- Replace the newest modal assumption with an ordinary input of boxed type.
  bind-input : ∀ {Δ Γ U A} → Δ , U ؛ Γ ⊢ A → Δ ؛ Γ , □ U ⊢ A
  bind-input t = letbox (var Z) (Source.rename (λ u → u) S_ t)

  modal-lambdas : ∀ Δ → Δ ؛ ε ⊢ A → ε ؛ ε ⊢ arrows □_ Δ A
  modal-lambdas ε t = t
  modal-lambdas (Δ , A) t = modal-lambdas Δ (lam (bind-input t))

  supply : (D : Applicative) (F : Formula → Formula) (Γ : Ctx) →
    El D (arrows F Γ A) → Env Γ (λ X → El D (F X)) → El D A
  supply D F ε f γ = f
  supply D F (Γ , A) f γ = app D (supply D F Γ f (λ x → γ (S x))) (γ Z)

  tracker : ∀ {Δ Γ A} → Δ ؛ Γ ⊢ A → F.Closed (ty (arrows □_ Δ (arrows (λ X → X) Γ A)))
  tracker {Δ} {Γ} t = compile (modal-lambdas Δ (ordinary-lambdas Γ t))

  run-tracker : ∀ {Δ Γ A} → Δ ؛ Γ ⊢ A →
    Env Δ (λ X → F.Closed (ty (□ X))) → Env Γ (λ X → F.Closed (ty X)) → F.Closed (ty A)
  run-tracker {Δ} {Γ} t qs xs = supply (base programs) (λ X → X) Γ (supply (base programs) □_ Δ (tracker t) qs) xs

  -- Compile directly with free System F variables. Only names from the modal
  -- context can occur under a source box. Each modal input is bound by letbox,
  -- so the caller can supply any computation producing the required quotation.
  scoped : F.Context F.∅ → Applicative
  El (scoped Ξ) = Scoped Ξ
  lit (scoped Ξ) c = closed (constant-term c)
  op (scoped Ξ) = emit

  with-inputs : ∀ {Γ A Ξ} Δ → Δ ؛ Γ ⊢ A → Env Δ (λ U → Scoped Ξ (□ U)) → Env Γ (Scoped Ξ) → Scoped Ξ A
  with-inputs ε t qs xs = interpret programs (scoped _) closed (λ ()) xs t
  with-inputs (Δ , U) t qs xs = with-inputs Δ (bind-input t)
    (λ u → qs (S u)) (extend xs (qs Z))

  context : F.Context F.∅ → (Formula → Formula) → Ctx → F.Context F.∅
  context Ξ tag ε = Ξ
  context Ξ tag (Γ , A) = context Ξ tag Γ F., ty (tag A)

  private
    index : ∀ Ξ tag {A} Γ → Γ ∋ A → F.∅ F.؛ context Ξ tag Γ ∋ ty (tag A)
    index Ξ tag (Γ , _) Z = F.Z
    index Ξ tag (Γ , _) (S x) = F.S (index Ξ tag Γ x)

    before : ∀ {Ξ} tag Γ → F.Rename F.∅ Ξ (context Ξ tag Γ)
    before tag ε x = x
    before tag (Γ , A) x = F.S (before tag Γ x)

  target-context : Ctx → Ctx → F.Context F.∅
  target-context Δ Γ = context (context F.∅ □_ Δ) (λ X → X) Γ

  modal-var : ∀ {A} Δ Γ → Δ ∋ A → F.∅ F.؛ target-context Δ Γ ∋ ty (□ A)
  modal-var Δ Γ u = before (λ X → X) Γ (index F.∅ □_ Δ u)

  ordinary-var : ∀ {A} Δ Γ → Γ ∋ A → F.∅ F.؛ target-context Δ Γ ∋ ty A
  ordinary-var Δ Γ = index (context F.∅ □_ Δ) (λ X → X) Γ

  private
    ordinary-inputs : ∀ Δ Γ → Env Γ (Scoped (target-context Δ Γ))
    ordinary-inputs Δ ε = λ ()
    ordinary-inputs Δ (Γ , A) x = F.` ordinary-var Δ (Γ , A) x

  compile-open : ∀ {Δ Γ A} → Δ ؛ Γ ⊢ A → F.∅ F.؛ target-context Δ Γ ⊢ ty A
  compile-open {Δ} {Γ} t = with-inputs Δ t (λ u → F.` modal-var Δ Γ u) (ordinary-inputs Δ Γ)

  compile-open-closed : ∀ {A} (t : Closed A) → compile-open t ≡ compile t
  compile-open-closed t = refl

  private
    assign : ∀ {Ξ Ψ} tag Γ → F.Subst F.∅ Ξ Ψ → Env Γ (λ A → Scoped Ψ (tag A)) →
      F.Subst F.∅ (context Ξ tag Γ) Ψ
    assign tag ε ρ xs = ρ
    assign tag (Γ , _) ρ xs F.Z = xs Z
    assign tag (Γ , _) ρ xs (F.S x) = assign tag Γ ρ (λ y → xs (S y)) x

    assign-index : ∀ {Ξ Ψ A} tag Γ (ρ : F.Subst F.∅ Ξ Ψ) (xs : Env Γ (λ B → Scoped Ψ (tag B))) (x : Γ ∋ A) →
      assign tag Γ ρ xs (index Ξ tag Γ x) ≡ xs x
    assign-index tag (Γ , _) ρ xs Z = refl
    assign-index tag (Γ , _) ρ xs (S x) = assign-index tag Γ ρ (λ y → xs (S y)) x

    assign-before : ∀ {Ξ Ψ T} tag Γ (ρ : F.Subst F.∅ Ξ Ψ) (xs : Env Γ (λ B → Scoped Ψ (tag B))) (x : F.∅ F.؛ Ξ ∋ T) →
      assign tag Γ ρ xs (before tag Γ x) ≡ ρ x
    assign-before tag ε ρ xs x = refl
    assign-before tag (Γ , _) ρ xs x = assign-before tag Γ ρ (λ y → xs (S y)) x

  closing-subst : ∀ {Δ Γ} → Env Δ (λ B → F.Closed (ty (□ B))) → Env Γ (λ B → F.Closed (ty B)) →
    F.Subst F.∅ (target-context Δ Γ) F.∅
  closing-subst {Δ} {Γ} qs xs = assign (λ B → B) Γ (assign □_ Δ (λ ()) qs) xs

  lookup-modal : ∀ {Δ Γ A} (qs : Env Δ (λ B → F.Closed (ty (□ B)))) (xs : Env Γ (λ B → F.Closed (ty B))) (u : Δ ∋ A) →
    closing-subst qs xs (modal-var Δ Γ u) ≡ qs u
  lookup-modal {Δ} {Γ} qs xs u = trans (assign-before (λ B → B) Γ (assign □_ Δ (λ ()) qs) xs (index F.∅ □_ Δ u))
    (assign-index □_ Δ (λ ()) qs u)

  lookup-ordinary : ∀ {Δ Γ A} (qs : Env Δ (λ B → F.Closed (ty (□ B)))) (xs : Env Γ (λ B → F.Closed (ty B))) (x : Γ ∋ A) →
    closing-subst qs xs (ordinary-var Δ Γ x) ≡ xs x
  lookup-ordinary {Δ} {Γ} qs xs = assign-index (λ B → B) Γ (assign □_ Δ (λ ()) qs) xs

  -- Substitution and reduction laws for the target primitives.
  module _ where
    open Operators
    open F using (ƛ_; `_; Z; S_; _·_; rename; exts; subst; _[_]; Z↦; _—↠_)
    private variable B C : Formula

    private
      as-renaming : ∀ {T Γ} (c : F.Closed T) → closed {Γ = Γ} c ≡ rename (λ ()) c
      as-renaming {Γ = F.∅} c = sym (trans (F.rename-cong (λ ()) c) (V.rename-id c))
      as-renaming {Γ = Γ F., _} c = refl

    closed-sub : ∀ {T Γ Ψ} (σ : F.Subst F.∅ Γ Ψ) (c : F.Closed T) → subst σ (closed c) ≡ closed c
    closed-sub σ c = begin
      subst σ (closed c)           ≡⟨ cong (subst σ) (as-renaming c) ⟩
      subst σ (rename from-∅ c)    ≡˘⟨ F.subst-∘ σ from-∅ c ⟩
      subst (λ x → σ (from-∅ x)) c ≡⟨ F.subst-cong (λ ()) c ⟩
      subst (λ x → ` from-∅ x) c   ≡⟨ F.subst-∘ `_ from-∅ c ⟩
      subst `_ (rename from-∅ c)   ≡⟨ F.subst-` _ ⟩
      rename from-∅ c              ≡˘⟨ as-renaming c ⟩
      closed c                     ∎
      where
        open Eq.≡-Reasoning
        from-∅ : ∀ {Ξ} → F.Rename F.∅ F.∅ Ξ
        from-∅ = λ ()

    emit-subst : ∀ {Γ Ψ} (σ : F.Subst F.∅ Γ Ψ) (o : Op A B C) (a : Scoped Γ A) (b : Scoped Γ B) →
      subst σ (emit o a b) ≡ emit o (subst σ a) (subst σ b)
    emit-subst σ apply a b = refl
    emit-subst σ constant a b = cong ƛ_ (V.weaken-subst σ a)
    emit-subst σ (under o) f g = cong ƛ_ (trans (emit-subst (exts σ) o _ _)
      (cong₂ (λ f′ g′ → emit o (f′ · ` Z) (g′ · ` Z)) (V.weaken-subst σ f) (V.weaken-subst σ g)))
    emit-subst σ (quoted o) q r = cong (λ c → BP.`splice · (BP.`splice · c · subst σ q) · subst σ r)
      (closed-sub σ (BP.`quote (ƛ ƛ emit o (` S Z) (` Z))))

    under-β : ∀ {Γ U} (o : Op A B C) (f : Scoped Γ (U ⇒ A)) (g : Scoped Γ (U ⇒ B)) (a : Scoped Γ U) →
      emit (under {U = U} o) f g · a —↠ emit o (f · a) (g · a)
    under-β o f g a = begin
      (ƛ body) · a
      —→⟨ F.β-ƛ ⟩
      body [ a ]
      ≡⟨ trans (emit-subst (Z↦ a) o (rename S_ f · ` Z) (rename S_ g · ` Z))
          (cong₂ (λ f′ g′ → emit o (f′ · a) (g′ · a)) (F.cancel f a) (F.cancel g a)) ⟩
      emit o (f · a) (g · a)
      ∎
      where
        open F.—↠-Reasoning
        body = emit o (rename S_ f · ` Z) (rename S_ g · ` Z)

    quoted-β : (o : Op A B C) (a : F.Closed (ty A)) (b : F.Closed (ty B)) →
      emit (quoted o) (BP.`quote a) (BP.`quote b) —↠ BP.`quote (emit o a b)
    quoted-β o a b = begin
      BP.`splice · (BP.`splice · BP.`quote (ƛ ƛ body) · BP.`quote a) · BP.`quote b
      —↠⟨ F.·-congₗ (F.·-congᵣ (BPS.`splice-quote (ƛ body) a)) ⟩
      BP.`splice · BP.`quote (ƛ subst (exts (Z↦ a)) body) · BP.`quote b
      —↠⟨ BPS.`splice-quote _ b ⟩
      BP.`quote (subst (exts (Z↦ a)) body [ b ])
      ≡⟨ cong BP.`quote (trans (cong (_[ b ]) (emit-subst (exts (Z↦ a)) o _ _))
            (trans (emit-subst (Z↦ b) o _ _) (cong (λ a′ → emit o a′ b) (F.cancel a b)))) ⟩
      BP.`quote (emit o a b)
      ∎
      where
        open F.—↠-Reasoning
        body = emit o (` S Z) (` Z)

    emit-cong : ∀ {Γ} (o : Op A B C) {a a′ : Scoped Γ A} {b b′ : Scoped Γ B} →
      a —↠ a′ → b —↠ b′ → emit o a b —↠ emit o a′ b′
    emit-cong apply h j = F.—↠-trans (F.·-congₗ h) (F.·-congᵣ j)
    emit-cong constant h j = F.ƛ-cong (V.weaken-reduction h)
    emit-cong (under o) h j = F.ƛ-cong (emit-cong o (F.·-congₗ (V.weaken-reduction h)) (F.·-congₗ (V.weaken-reduction j)))
    emit-cong (quoted o) h j = F.—↠-trans (F.·-congₗ (F.·-congᵣ (F.·-congᵣ h))) (F.·-congᵣ j)
