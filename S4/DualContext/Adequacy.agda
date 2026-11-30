module S4.DualContext.Adequacy where

open import S4.DualContext.Syntax using (module Instantiation; instantiate-term; Context; plug; Closed; _—↠_; Formula; ⊤; □_; _؛_⊢_; _∋_; Env; Z; S_; extend; box; subst)
open import S4.DualContext.Observation
open import S4.DualContext.SystemF using (Types; module Target)
import S4.DualContext.Assemblies as Semantics
open import S4.Assemblies using (Assembly; empty-assembly; module Interpretation)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive as Star using (_◅_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; sym; trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import SystemF as F
import SelfInterpreter as BP

open Instantiation using (instantiate)

private variable A B : Formula

module Model (types : Types) (atoms : ∀ p → Assembly (types p)) where
  open Semantics.Model types atoms
  open Target types using (compile; compile-open; closing-subst; lookup-modal; lookup-ordinary)
  open Interpretation types atoms

  private
    module V (A : Formula) = Setoid (Assembly.values ⟦ A ⟧)

    steps-sound : {t u : Closed A} → t —↠ u → closed-point t ≈ closed-point u
    steps-sound {A} Star.ε = equal (V.refl A)
    steps-sound {A} (r ◅ rs) = equal (V.trans A (agree (reduction-sound no-points no-points r)) (agree (steps-sound rs)))

  -- Any source reduction to a box determines the literal name stored by the
  -- assembly. In particular, this applies to the trace returned by evaluate-box.
  observed-payload : {t : Closed (□ A)} {p : Closed A} → t —↠ box p →
    payload (closed-point t) ≃ denote no-points (λ ()) p
  observed-payload r with agree (steps-sound r)
  ... | n , v = exact-name n (equal v)

  observed-name : {t : Closed (□ A)} {p : Closed A} → t —↠ box p →
    name (payload (closed-point t)) ≡ compile p
  observed-name {p = p} r = trans (same-name (observed-payload r)) (closed-name-in no-points (λ ()) p)

  compile-to-quote : {t : Closed (□ A)} {p : Closed A} → t —↠ box p → compile t F.—↠ BP.`quote (compile p)
  compile-to-quote {t = t} r = Eq.subst₂ F._—↠_ (closed-name t)
    (cong BP.`quote (observed-name r)) (realizes (closed-point t))

  computes-observation : (t : Closed (□ A)) → compile t F.—↠ BP.`quote (compile (observe t))
  computes-observation t = compile-to-quote (proj₂ (evaluate-box t))

  -- The open compiler accepts computations of boxed type for Δ. Source
  -- substitution inserts their observed payloads, including beneath box.
  open-adequacy : ∀ {Δ Γ} (t : Δ ؛ Γ ⊢ □ A) (qs : Env Δ (λ B → Closed (□ B))) (xs : Env Γ Closed) →
    F.subst (closing-subst (λ u → compile (qs u)) (λ x → compile (xs x))) (compile-open t)
      F.—↠ BP.`quote (compile (observe (subst (λ u → observe (qs u)) xs t)))
  open-adequacy {A} {Δ} {Γ} t qs xs = F.—↠-trans
    (close-open t σ boxes vars (λ u → trans (lookup-modal ms ns u) (sym (closed-name (qs u))))
      (λ x → trans (lookup-ordinary ms ns x) (sym (closed-name (xs x)))))
    (Eq.subst (λ m → name result F.—↠ BP.`quote m) payload-name (realizes result))
    where
      ms = λ {B} (u : Δ ∋ B) → compile (qs u)
      ns = λ {B} (x : Γ ∋ B) → compile (xs x)
      σ = closing-subst ms ns
      boxes : Env Δ (λ B → Point (□ B))
      boxes u = closed-point (qs u)
      vars : Env Γ Point
      vars x = closed-point (xs x)
      μ : Env Δ Closed
      μ u = observe (qs u)
      result = denote (λ u → payload (boxes u)) vars t
      source = subst μ xs t

      agreement : result ≈ closed-point source
      agreement = Eq.subst (result ≈_) (closing-denotation μ xs t)
        (env-congruent (λ u → observed-payload (proj₂ (evaluate-box (qs u)))) (λ {B} _ → equal (V.refl B)) t)

      payload-name = trans (proj₁ (agree agreement)) (observed-name (proj₂ (evaluate-box source)))

  private
    plug-cong : (c : Context A B) (t u : Closed A) → closed-point t ≈ closed-point u →
      closed-point (plug c t) ≈ closed-point (plug c u)
    plug-cong c t u h = Eq.subst₂ _≈_ (closing-denotation (λ ()) (extend (λ ()) t) c)
      (closing-denotation (λ ()) (extend (λ ()) u) c) (env-congruent (λ ()) (λ { Z → h ; (S ()) }) c)

  observes-equal : (t u : Closed A) → closed-point t ≈ closed-point u → (c : Context A (□ B)) →
    compile (observe (plug c t)) ≡ compile (observe (plug c u))
  observes-equal t u h c = trans (sym (observed-name (proj₂ (evaluate-box (plug c t)))))
    (trans (proj₁ (agree (plug-cong c t u h))) (observed-name (proj₂ (evaluate-box (plug c u)))))

-- The source supplies p independently of the target types and atom assemblies.
adequacy : (types : Types) (t : Closed (□ A)) →
  let open Target types in Σ (Closed A) λ p → (t —↠ box p) × (compile t F.—↠ BP.`quote (compile p))
adequacy types t = observe t , proj₂ (evaluate-box t) , Model.computes-observation types (λ _ → empty-assembly) t

ContextuallyEqual : Closed A → Closed A → Set
ContextuallyEqual {A} t u = ∀ σ types (c : Context (instantiate σ A) (□ ⊤)) →
  Target.compile types (observe (plug c (instantiate-term σ t))) ≡ Target.compile types (observe (plug c (instantiate-term σ u)))

AssemblyEqual : Closed A → Closed A → Set₁
AssemblyEqual t u = ∀ σ types atoms →
  let open Semantics.Model types atoms
  in closed-point (instantiate-term σ t) ≈ closed-point (instantiate-term σ u)

assembly⇒contextual : (t u : Closed A) → AssemblyEqual t u → ContextuallyEqual t u
assembly⇒contextual t u h σ types = Model.observes-equal types (λ _ → empty-assembly)
  (instantiate-term σ t) (instantiate-term σ u) (h σ types (λ _ → empty-assembly))
