module CombinedQuotation where

open import SystemF
open —↠-Reasoning
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)
open import Data.Bool using (false; true)
import Data.Product as P
import SystemF.Product as Pair
import SelfInterpreter as E
import ChurchEncoding as C
import QuotationInteractions as I
import CombinedQuotation.Guard as Guard
import CombinedQuotation.Pair as QuotedPair
open import CombinedQuotation.Programs
open import Structures using (ExplicitQuotation)
open import SystemF.Applicative using (systemF)

variable A B : Type ∅

⊠_ : Type ∅ → Type ∅
⊠ A = E.□ A Pair.× C.Code

-- Q(M) = ΛR. λk. k (quote M) ⌜M⌝
`quote : Closed A → Closed (⊠ A)
`quote M = Pair.pair (E.`quote M) C.⌜ M ⌝

normal-quote : (M : Closed A) → Normal (`quote M)
normal-quote M = ′ Λ (″ ƛ (‴ ((″ ((″ (` Z)) · E.rename-preserves-normal S_ executable))
  · E.rename-preserves-normal S_ code)))
  where
    executable = Eq.subst Normal (Eq.sym (QuotedPair.weaken-quote M)) (E.normal-`quote (⊢-typeRename S_ M))
    code = Eq.subst Normal (Eq.sym (C.weaken-type-encode {Γ = ∅} (C.term-tree M))) (C.normal-encode (C.term-tree M))

quote-injective : (M N : Closed A) → `quote M ≡ `quote N → M ≡ N
quote-injective M N h = C.quote-injective M N
  (Pair.pair-snd-injective {m = E.`quote M} {m′ = E.`quote N} C.⌜ M ⌝ C.⌜ N ⌝ h)

quote-reduction-injective : (M N : Closed A) → `quote M —↠ `quote N → M ≡ N
quote-reduction-injective M N steps = quote-injective M N (normal-reduct (normal-quote M) steps)

Fields : Type ∅ → Sort
Fields A = term (E.□ A) ⊗ tree

fields : (M : Closed A) → Real (Fields A) (`quote M) (E.`quote M P., C.term-tree M)
fields M = _ P., _ P., done _ P., done _ P., done _

forget : Closed (⊠ A ⇒ C.Code)
forget = Pair.snd

forget-quote : (M : Closed A) → forget · `quote M —↠ C.⌜ M ⌝
forget-quote M =
  begin
    forget · `quote M
  —↠⟨ Pair.snd-β (E.`quote M) C.⌜ M ⌝ ⟩
    C.⌜ M ⌝
  ∎

unquote′ : Expr G (term (E.□ A) ⇛ term A)
unquote′ = constant (E.`unquote ·_) E.`unquote ·-congᵣ

eval-expr : Expr ε (Fields A ⇛ term A)
eval-expr = lam (unquote′ ∙ˢ first x₀)

`unquote : Closed (⊠ A ⇒ A)
`unquote = program eval-expr

unquote-quote : (M : Closed A) → `unquote · `quote M —↠ M
unquote-quote M =
  begin
    `unquote · `quote M
  —↠⟨ correct eval-expr (fields M) ⟩
    E.`unquote · E.`quote M
  —↠⟨ E.`unquote-`quote M ⟩
    M
  ∎

apply-both : ∀ {X Y Z} {f g : Closed (X ⇒ Y ⇒ Z)} {x x′ : Closed X} {y y′ : Closed Y}
  → f —↠ g → x —↠ x′ → y —↠ y′ → f · x · y —↠ g · x′ · y′
apply-both {f = f} {g} {x} {x′} {y} {y′} f↠g x↠x′ y↠y′ =
  begin
    f · x · y
  —↠⟨ ·-congₗ (·-congₗ f↠g) ⟩
    g · x · y
  —↠⟨ ·-congₗ (·-congᵣ x↠x′) ⟩
    g · x′ · y
  —↠⟨ ·-congᵣ y↠y′ ⟩
    g · x′ · y′
  ∎

construct : Expr G (term (E.□ A)) → Expr G tree → Expr G (term (⊠ A))
construct {A = A} e c = constant {D = term (E.□ A) ⇛ tree ⇛ term (⊠ A)}
  (λ t u → Pair.pack · t · C.encode u) Pair.pack (λ r s → apply-both (done _) r s) ∙ˢ e ∙ˢ c

appE : Expr G (term (E.□ (A ⇒ B))) → Expr G (term (E.□ A)) → Expr G (term (E.□ B))
appE {A = A} {B} f x = constant {D = term (E.□ (A ⇒ B)) ⇛ term (E.□ A) ⇛ term (E.□ B)}
  (λ e d → E.`K · e · d) E.`K (λ r s → apply-both (done _) r s) ∙ˢ f ∙ˢ x

appC : Expr G tree → Expr G tree → Expr G tree
appC f x = constant {D = tree ⇛ tree ⇛ tree} C.app-tree C.app-code
  (λ {u} {l} r {v} {t} s → begin
     C.app-code · u · v
   —↠⟨ apply-both (done C.app-code) r s ⟩
     C.app-code · C.encode l · C.encode t
   —↠⟨ C.binary-β (C.app-pattern (C.slot false) (C.slot true)) l t ⟩
     C.encode (C.app-tree l t)
   ∎) ∙ˢ f ∙ˢ x

K-expr : Expr ε (Fields (A ⇒ B) ⇛ Fields A ⇛ term (⊠ B))
K-expr = lam₂ (construct (appE (first x₁) (first x₀)) (appC (second x₁) (second x₀)))

`K : Closed (⊠ (A ⇒ B) ⇒ ⊠ A ⇒ ⊠ B)
`K = program K-expr

K-quote : (M : Closed (A ⇒ B)) (N : Closed A) → `K · `quote M · `quote N —↠ `quote (M · N)
K-quote M N =
  begin
    `K · `quote M · `quote N
  —↠⟨ correct K-expr (fields M) (fields N) ⟩
    Pair.pack · (E.`K · E.`quote M · E.`quote N) · C.⌜ M · N ⌝
  —↠⟨ ·-congₗ (·-congᵣ (E.`K-`quote M N)) ⟩
    Pair.pack · E.`quote (M · N) · C.⌜ M · N ⌝
  —↠⟨ Pair.pack-β (E.`quote (M · N)) C.⌜ M · N ⌝ ⟩
    `quote (M · N)
  ∎

tree-quote : ∀ {G} → Expr G (tree ⇛ term (E.□ C.Code))
tree-quote = constant (λ t → E.`quote (C.encode t)) I.quote-tree
  (λ {u} {t} h → begin
     I.quote-tree · u
   —↠⟨ ·-congᵣ h ⟩
     I.quote-tree · C.encode t
   —↠⟨ I.quote-tree-β t ⟩
     E.`quote (C.encode t)
   ∎)

quote-tree-code : ∀ {G} → Expr G (tree ⇛ tree)
quote-tree-code = constant (λ t → C.term-tree (C.encode t)) C.quote-code
  (λ {u} {t} h → begin
     C.quote-code · u
   —↠⟨ ·-congᵣ h ⟩
     C.quote-code · C.encode t
   —↠⟨ C.quote-encode t ⟩
     C.⌜ C.encode t ⌝
   ∎)

-- Build the syntax of the combined quotation from the syntax of its input.
quote-syntax : (A : Type ∅) → Expr G tree → Expr G tree
quote-syntax A t = code-pair ∙ˢ (global Guard.guard-program ∙ˢ t) ∙ˢ (quote-tree-code ∙ˢ t)
  where
    patternA = QuotedPair.pair-pattern (E.□ A) C.Code
    code-pair : ∀ {G} → Expr G (tree ⇛ tree ⇛ tree)
    code-pair = constant (λ e c → C.fill patternA (C.choose e c)) (C.binary patternA)
      (λ {u} {l} r {v} {t} s → begin
         C.binary patternA · u · v
       —↠⟨ apply-both (done (C.binary patternA)) r s ⟩
         C.binary patternA · C.encode l · C.encode t
       —↠⟨ C.binary-β patternA l t ⟩
         C.encode (C.fill patternA (C.choose l t))
       ∎)

quote-syntax-correct : (M : Closed A) → denote (lam (quote-syntax A x₀)) (C.term-tree M) ≡ C.term-tree (`quote M)
quote-syntax-correct {A} M = Eq.trans
  (Eq.cong (λ t → C.fill patternA (C.choose t (C.term-tree C.⌜ M ⌝))) (Guard.guard-syntax M))
  (Eq.sym (QuotedPair.pair-tree (E.`quote M) C.⌜ M ⌝))
  where patternA = QuotedPair.pair-pattern (E.□ A) C.Code

-- Given (e,c), quote both fields twice and assemble the same Church pair.
four-expr : (A : Type ∅) → Expr ε (Fields A ⇛ term (⊠ (⊠ A)))
four-expr A = lam (construct (exec-pair ∙ˢ (dup ∙ˢ first x₀) ∙ˢ (tree-quote ∙ˢ second x₀))
  (quote-syntax A (second x₀)))
  where
    exec-pair : ∀ {G} → Expr G (term (E.□ (E.□ A)) ⇛ term (E.□ C.Code) ⇛ term (E.□ (⊠ A)))
    exec-pair = constant (λ e c → QuotedPair.quotePair · e · c) QuotedPair.quotePair (λ r s → apply-both (done _) r s)
    dup : ∀ {G} → Expr G (term (E.□ A) ⇛ term (E.□ (E.□ A)))
    dup = constant (E.`4 ·_) E.`4 ·-congᵣ

`4 : Closed (⊠ A ⇒ ⊠ (⊠ A))
`4 {A} = program (four-expr A)

four-quote : (M : Closed A) → `4 · `quote M —↠ `quote (`quote M)
four-quote {A} M =
  begin
    `4 · `quote M
  —↠⟨ correct (four-expr A) (fields M) ⟩
    Pair.pack · (QuotedPair.quotePair · (E.`4 · E.`quote M) · E.`quote C.⌜ M ⌝) · C.encode pair-tree
  —↠⟨ ·-congₗ (·-congᵣ (·-congₗ (·-congᵣ (E.`4-`quote M)))) ⟩
    Pair.pack · (QuotedPair.quotePair · E.`quote (E.`quote M) · E.`quote C.⌜ M ⌝) · C.encode pair-tree
  —↠⟨ ·-congₗ (·-congᵣ (QuotedPair.quotePair-β (E.`quote M) C.⌜ M ⌝)) ⟩
    Pair.pack · E.`quote (`quote M) · C.encode pair-tree
  ≡⟨ Eq.cong (λ t → Pair.pack · E.`quote (`quote M) · C.encode t) (quote-syntax-correct M) ⟩
    Pair.pack · E.`quote (`quote M) · C.⌜ `quote M ⌝
  —↠⟨ Pair.pack-β (E.`quote (`quote M)) C.⌜ `quote M ⌝ ⟩
    `quote (`quote M)
  ∎
  where
    pair-tree = denote (lam (quote-syntax A x₀)) (C.term-tree M)

explicitQuotation : ExplicitQuotation systemF
explicitQuotation = record
  { quotation = record
      { Box = ⊠_; ⌜_⌝ = `quote; quote-injective = quote-injective
      ; app-code = `K; app-quote = K-quote }
  ; eval-code = `unquote
  ; dup-code = `4
  ; eval-quote = unquote-quote
  ; dup-quote = four-quote
  }
