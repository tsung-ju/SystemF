module CombinedQuotation.Pair where

open import SystemF
open —↠-Reasoning
import SystemF.Product as P
import SystemF.SyntaxTree as Syntax
open Syntax using (embed-tree; weaken-tree)
import ChurchEncoding as C
import SelfInterpreter as E
import QuotationInteractions as I
import CombinedQuotation.Guard as G
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Data.Bool using (Bool; false; true)

variable
  Δ Θ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

-- Re-embedding a closed term under the two binders of a Church pair keeps
-- every de Bruijn index in its syntax tree.
empty : Rename Δ ∅ Γ
empty ()

embed : Δ ؛ ∅ ⊢ A → Δ ؛ Γ ⊢ A
embed = rename empty

pair-pattern : (X Y : Type ∅) → C.Pattern Bool
pair-pattern X Y = C.pair (C.lit (C.number 3)) (C.pair (C.lit (C.number 1)) (C.pair (C.lit (C.type-tree H))
  (C.app-pattern (C.app-pattern (C.lit (C.var-tree 0)) (C.slot false)) (C.slot true))))
  where H = typeWeaken X ⇒ typeWeaken Y ⇒ ` Z

pair-tree : ∀ {X Y} (m : Closed X) (n : Closed Y)
  → C.term-tree (P.pair m n) ≡ C.fill (pair-pattern X Y) (C.choose (C.term-tree m) (C.term-tree n))
pair-tree {X} {Y} m n = cong₂ (λ l r → C.fill (pair-pattern X Y) (C.choose l r))
  (trans (embed-tree _ S_) (weaken-tree m)) (trans (embed-tree _ S_) (weaken-tree n))

-- Guarding commutes with weakening a closed term under a fresh type variable.
weaken-quote : (m : Closed A) → ⊢-typeRename S_ (E.`quote m) ≡ E.`quote (⊢-typeRename S_ m)
weaken-quote m = Syntax.unpack (Syntax.term-tree-injective _ _
  (trans (weaken-tree (E.`quote m)) (trans (sym (G.guard-syntax m))
    (trans (cong (G.analyze-guard) (sym (weaken-tree m))) (G.guard-syntax (⊢-typeRename S_ m))))))

embed-ren : (m : Δ ؛ ∅ ⊢ A) (ρ : Rename Δ ∅ Γ) (τ : Rename Δ Γ Γ′)
  → rename τ (rename ρ m) ≡ embed m
embed-ren m ρ τ = trans (sym (rename-∘ τ ρ m)) (rename-cong (λ ()) m)

embed-sub : (m : Δ ؛ ∅ ⊢ A) (ρ : Rename Δ ∅ Γ) (σ : Subst Δ Γ Γ′)
  → subst σ (rename ρ m) ≡ embed m
embed-sub m ρ σ = trans (sym (subst-∘ σ ρ m))
  (trans (subst-cong (λ ()) m) (trans (subst-∘ `_ empty m) (subst-` (embed m))))

embed-type : (m : Closed A) (ρ : Rename ∅ ∅ Γ) → ⊢-typeRename S_ (rename ρ m) ≡ embed (⊢-typeRename S_ m)
embed-type m ρ = Syntax.equal-view (trans (Syntax.view-ren Syntax.same S_ _) (trans (Syntax.view-rename (Syntax.ren S_ Syntax.same) ρ (λ ()) m)
  (sym (trans (Syntax.view-rename Syntax.same empty (λ ()) _) (Syntax.view-ren Syntax.same S_ m)))))

private
  quotePair-body : ∀ {X Y} → ∅ ؛ ∅ , E.□ X , E.□ Y ⊢ E.□ (X P.× Y)
  quotePair-body = ƛ Λ ƛ I.guard (S Z) (I.guard (S Z) (` Z) (` S S S Z · ` S Z)) (` S S Z · ` S Z)

-- quotePair u v = λi. ΛR. λk. i (i k (u i)) (v i)
quotePair : ∀ {X Y} → Closed (E.□ X ⇒ E.□ Y ⇒ E.□ (X P.× Y))
quotePair = ƛ ƛ quotePair-body

under-guard : ∀ {H : Type (∅ ,·)} {X} (m : Closed X) →
  (embed {Γ = ∅ , E.`Id , H} (⊢-typeRename S_ (E.`quote m)) · ` S Z)
    —↠ rename E.swapCtx (E.`prequote (rename S_ (⊢-typeRename S_ m)))
under-guard {H} m =
  begin
    embed (⊢-typeRename S_ (E.`quote m)) · ` S Z
  ≡⟨ cong (λ e → embed {Γ = ∅ , E.`Id , H} e · ` S Z) (weaken-quote m) ⟩
    embed (E.`quote a) · ` S Z
  —→⟨ β-ƛ ⟩
    rename (ext empty) q [ ` S Z ]
  ≡⟨ beta ⟩
    rename ρ q
  ≡⟨ sym body ⟩
    rename E.swapCtx (E.`prequote (rename S_ a))
  ∎
  where
    a = ⊢-typeRename S_ m
    q = E.`prequote a
    ρ : Rename (∅ ,·) (∅ , E.`Id) (∅ , E.`Id , H)
    ρ Z = S Z
    ρ (S ())
    beta : (rename (ext empty) q [ ` S Z ]) ≡ rename ρ q
    beta = trans (sym (subst-∘ (Z↦ (` S Z)) (ext empty) q))
      (trans (subst-cong (λ { Z → refl ; (S ()) }) q) (trans (subst-∘ `_ ρ q) (subst-` (rename ρ q))))
    body : rename E.swapCtx (E.`prequote (rename S_ a)) ≡ rename ρ q
    body = trans (cong (rename E.swapCtx) (E.`prequote-rename S_ a))
      (trans (sym (rename-∘ E.swapCtx (ext S_) q)) (rename-cong (λ { Z → refl ; (S ()) }) q))

quotePair-β : ∀ {X Y} (m : Closed X) (n : Closed Y)
  → quotePair · E.`quote m · E.`quote n —↠ E.`quote (P.pair m n)
quotePair-β {X} {Y} m n =
  begin
    quotePair · qm · qn
  —→⟨ ξ-·ₗ β-ƛ ⟩
    ((ƛ quotePair-body) [ qm ]) · qn
  —→⟨ β-ƛ ⟩
    subst (exts (Z↦ qm)) quotePair-body [ qn ]
  ≡⟨ cong₂ body left right ⟩
    body (embed a) (embed b)
  —↠⟨ ƛ-cong (Λ-cong (ƛ-cong (·-congₗ (·-congᵣ (·-congᵣ (under-guard m)))))) ⟩
    ƛ Λ ƛ I.guard (S Z) (I.guard (S Z) (` Z) (rename E.swapCtx (E.`prequote (rename S_ (⊢-typeRename S_ m)))))
                         (embed b · ` S Z)
  —↠⟨ ƛ-cong (Λ-cong (ƛ-cong (·-congᵣ (under-guard n)))) ⟩
    E.`quote (P.pair m n)
  ∎
  where
    H = typeWeaken X ⇒ typeWeaken Y ⇒ ` Z
    context = ∅ , E.`Id , H
    body : (∅ ,·) ؛ context ⊢ E.□ (typeWeaken X) → (∅ ,·) ؛ context ⊢ E.□ (typeWeaken Y) → Closed (E.□ (X P.× Y))
    body u v = ƛ Λ ƛ I.guard (S Z) (I.guard (S Z) (` Z) (u · ` S Z)) (v · ` S Z)

    qm = E.`quote m
    qn = E.`quote n
    σ = exts {B = H} (exts' (exts {B = E.`Id} (Z↦ qn)))
    a = ⊢-typeRename S_ qm
    b = ⊢-typeRename S_ qn
    left : subst σ (rename S_ (⊢-typeRename S_ (rename S_ (rename S_ qm)))) ≡ embed a
    left = trans (cong (λ x → subst σ (rename S_ (⊢-typeRename S_ x))) (embed-ren qm S_ S_))
      (trans (cong (λ x → subst σ (rename S_ x)) (embed-type qm empty))
       (trans (cong (subst σ) (embed-ren a empty S_)) (embed-sub a empty σ)))
    right : rename S_ (⊢-typeRename S_ (rename S_ qn)) ≡ embed {Γ = context} b
    right = trans (cong (rename S_) (embed-type qn S_)) (embed-ren b empty S_)
