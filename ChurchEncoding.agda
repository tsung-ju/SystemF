module ChurchEncoding where

import Structures
open import SystemF.Applicative using (systemF)

-- Intensional fixed points for closed System F terms, following
-- https://github.com/L-TChen/ModalTypeTheory/blob/a4d3cf67236716fa324daa3e5a929f38a33c39e9/src/SystemT/GodelNumbering.agda

open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Bool using (Bool; false; true)
open import Data.Unit using (⊤; tt)
open import SystemF
open import SystemF.ChurchTree public hiding (Δ; Δ′; Γ; Γ′; A; B; read-tree; read-left; read-encode; first; second)
open import SystemF.SyntaxTree public using (number; tag; type-index; term-index; type-tree; app-tree; term-tree; var-tree)
open —↠-Reasoning

variable
  Δ Δ′ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

⌜_⌝ : ∀ {A} → Closed A → Closed Code
⌜ m ⌝ = encode (term-tree m)

module Quotation where
  open import SystemF.ChurchTree public using (read-tree; read-left; read-encode; first; second)

  open import SystemF.SyntaxTree public using
    (number-injective; predecessor; type-index-injective; type-tree-injective;
     pack; variable-injective; term-tree-injective; unpack)

  quoted-term-injective : ∀ {A B} (m : Closed A) (n : Closed B) → ⌜ m ⌝ ≡ ⌜ n ⌝ → pack m ≡ pack n
  quoted-term-injective m n h = term-tree-injective m n (encode-injective _ _ h)

quote-injective : ∀ {A} (m n : Closed A) → ⌜ m ⌝ ≡ ⌜ n ⌝ → m ≡ n
quote-injective m n h = unpack (quoted-term-injective m n h)
  where open Quotation

quote-reduction-injective : ∀ {A} (m n : Closed A) → ⌜ m ⌝ —↠ ⌜ n ⌝ → m ≡ n
quote-reduction-injective m n steps = quote-injective m n (normal-reduct (normal-encode (term-tree m)) steps)

app-pattern : ∀ {V} → Pattern V → Pattern V → Pattern V
app-pattern l r = pair (lit (number 2)) (pair l r)

app-code : Closed (Code ⇒ Code ⇒ Code)
app-code = binary (app-pattern (slot false) (slot true))

app-quote : ∀ {A B} (f : Closed (A ⇒ B)) (m : Closed A) → app-code · ⌜ f ⌝ · ⌜ m ⌝ —↠ ⌜ f · m ⌝
app-quote f m = binary-β (app-pattern (slot false) (slot true)) (term-tree f) (term-tree m)

-- The syntax of ΛX. λz b. fold t z b has a fixed outer wrapper.
wrap : Pattern ⊤
wrap = pair (lit (number 3))
  (pair (lit (number 1)) (pair (lit (type-tree X))
    (pair (lit (number 1)) (pair (lit (type-tree (X ⇒ X ⇒ X))) (slot tt)))))
  where X = `_ {Δ = ∅ ,·} Z

body-branch : Pattern Bool
body-branch = app-pattern (app-pattern (lit (var-tree 0)) (slot false)) (slot true)

body-tree : Tree → Tree
body-tree leaf = var-tree 1
body-tree (fork l r) = fill body-branch (choose (body-tree l) (body-tree r))

body-syntax : (t : Tree) → term-tree (fold {Δ = ∅ ,·} {Γ = ∅ , ` Z , (` Z ⇒ ` Z ⇒ ` Z)} t (` S Z) (` Z)) ≡ body-tree t
body-syntax leaf = refl
body-syntax (fork l r) rewrite body-syntax l | body-syntax r = refl

-- Fold a code to the syntax of its body, then add its three binders.
quote-code : Closed (Code ⇒ Code)
quote-code = ƛ rename S_ (unary wrap) · ((` Z ∙ Code) · rename S_ (encode (var-tree 1)) · rename S_ (binary body-branch))

body-β : (t : Tree) → fold t (encode (var-tree 1)) (binary body-branch) —↠ encode (body-tree t)
body-β leaf = done _
body-β (fork l r) =
  begin
    branch-code · fold l zero-code branch-code · fold r zero-code branch-code
  —↠⟨ ·-congₗ (·-congᵣ (body-β l)) ⟩
    branch-code · encode (body-tree l) · fold r zero-code branch-code
  —↠⟨ ·-congᵣ (body-β r) ⟩
    branch-code · encode (body-tree l) · encode (body-tree r)
  —↠⟨ binary-β body-branch (body-tree l) (body-tree r) ⟩
    encode (body-tree (fork l r))
  ∎
  where
    zero-code = encode (var-tree 1)
    branch-code = binary body-branch

quote-encode : (t : Tree) → quote-code · encode t —↠ ⌜ encode t ⌝
quote-encode t =
  begin
    quote-code · code
  —→⟨ β-ƛ ⟩
    (rename S_ wrapper [ code ]) · ((code ∙ Code) · (rename S_ z [ code ]) · (rename S_ b [ code ]))
  ≡⟨ P.cong₂ _·_ (cancel wrapper code) (P.cong₂ (λ u v → (code ∙ Code) · u · v) (cancel z code) (cancel b code)) ⟩
    wrapper · ((code ∙ Code) · z · b)
  —↠⟨ ·-congᵣ (fold-β t z b) ⟩
    wrapper · fold t z b
  —↠⟨ ·-congᵣ (body-β t) ⟩
    wrapper · encode (body-tree t)
  —↠⟨ unary-β wrap (body-tree t) ⟩
    encode (fill wrap (λ _ → body-tree t))
  ≡⟨ P.cong (λ u → encode (fill wrap (λ _ → u))) (P.sym (body-syntax t)) ⟩
    ⌜ encode t ⌝
  ∎
  where
    code = encode t
    wrapper = unary wrap
    z = encode (var-tree 1)
    b = binary body-branch

quote-quote : ∀ {A} (m : Closed A) → quote-code · ⌜ m ⌝ —↠ ⌜ ⌜ m ⌝ ⌝
quote-quote m = quote-encode (term-tree m)

-- The diagonal used in SystemT.GodelNumbering works at this single code type.
-- diag ⌜g⌝ —↠ ⌜g ⌜g⌝⌝
diag : Closed (Code ⇒ Code)
diag = ƛ rename S_ app-code · ` Z · (rename S_ quote-code · ` Z)

diag-quote : ∀ {A} (g : Closed (Code ⇒ A)) → diag · ⌜ g ⌝ —↠ ⌜ g · ⌜ g ⌝ ⌝
diag-quote g =
  begin
    diag · ⌜ g ⌝
  —→⟨ β-ƛ ⟩
    (rename S_ app-code [ ⌜ g ⌝ ]) · ⌜ g ⌝ · ((rename S_ quote-code [ ⌜ g ⌝ ]) · ⌜ g ⌝)
  ≡⟨ P.cong₂ (λ a q → a · ⌜ g ⌝ · (q · ⌜ g ⌝)) (cancel app-code ⌜ g ⌝) (cancel quote-code ⌜ g ⌝) ⟩
    app-code · ⌜ g ⌝ · (quote-code · ⌜ g ⌝)
  —↠⟨ ·-congᵣ (quote-quote g) ⟩
    app-code · ⌜ g ⌝ · ⌜ ⌜ g ⌝ ⌝
  —↠⟨ app-quote g ⌜ g ⌝ ⟩
    ⌜ g · ⌜ g ⌝ ⌝
  ∎

-- stepAt A = λf x. f (diag x). Keep stepAt A applied to f as syntax
-- so the object-level program can build its code from ⌜f⌝ by application.
stepAt : (A : Type ∅) → Closed ((Code ⇒ A) ⇒ Code ⇒ A)
stepAt A = ƛ ƛ (` S Z · (rename S_ (rename S_ diag) · ` Z))

stepAt-β : ∀ {A} (f : Closed (Code ⇒ A)) (q : Closed Code) → stepAt A · f · q —↠ f · (diag · q)
stepAt-β {A} f q =
  begin
    stepAt A · f · q
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ rename S_ f · (rename S_ diag · ` Z)) · q
  —→⟨ β-ƛ ⟩
    (rename S_ f [ q ]) · (diag · q)
  ≡⟨ P.cong (λ h → h · (diag · q)) (cancel f q) ⟩
    f · (diag · q)
  ∎

gfix : ∀ {A} → Closed (Code ⇒ A) → Closed A
gfix {A} f = g · ⌜ g ⌝ where g = stepAt A · f

gfix-spec : ∀ {A} (f : Closed (Code ⇒ A)) → gfix f —↠ f · ⌜ gfix f ⌝
gfix-spec {A} f =
  begin
    gfix f
  —↠⟨ stepAt-β f ⌜ g ⌝ ⟩
    f · (diag · ⌜ g ⌝)
  —↠⟨ ·-congᵣ (diag-quote g) ⟩
    f · ⌜ gfix f ⌝
  ∎
  where g = stepAt A · f

-- A boxed A is represented by the code of a closed term of type A.
□_ : Type ∅ → Type ∅
□ A = Code

-- igfix A = λq. diag (app-code ⌜stepAt A⌝ q)
igfix : (A : Type ∅) → Closed (□ (□ A ⇒ A) ⇒ □ A)
igfix A = ƛ rename S_ diag · (rename S_ app-code · rename S_ ⌜ stepAt A ⌝ · ` Z)

igfix-quote : ∀ {A} (f : Closed (Code ⇒ A)) → igfix A · ⌜ f ⌝ —↠ ⌜ gfix f ⌝
igfix-quote {A} f =
  begin
    igfix A · ⌜ f ⌝
  —→⟨ β-ƛ ⟩
    (rename S_ diag [ ⌜ f ⌝ ]) · ((rename S_ app-code [ ⌜ f ⌝ ]) · (rename S_ ⌜ stepAt A ⌝ [ ⌜ f ⌝ ]) · ⌜ f ⌝)
  ≡⟨ P.cong₂ _·_ (cancel diag ⌜ f ⌝)
       (P.cong₂ (λ a s → a · s · ⌜ f ⌝) (cancel app-code ⌜ f ⌝) (cancel ⌜ stepAt A ⌝ ⌜ f ⌝)) ⟩
    diag · (app-code · ⌜ stepAt A ⌝ · ⌜ f ⌝)
  —↠⟨ ·-congᵣ (app-quote (stepAt A) f) ⟩
    diag · ⌜ stepAt A · f ⌝
  —↠⟨ diag-quote (stepAt A · f) ⟩
    ⌜ gfix f ⌝
  ∎

-- Taking f = λx. x gives a closed program that reduces to its own code.
quine : Closed Code
quine = gfix (ƛ ` Z)

quine-quotes-itself : quine —↠ ⌜ quine ⌝
quine-quotes-itself =
  begin
    quine
  —↠⟨ gfix-spec (ƛ ` Z) ⟩
    (ƛ ` Z) · ⌜ quine ⌝
  —→⟨ β-ƛ ⟩
    ⌜ quine ⌝
  ∎

quotation : Structures.Quotation systemF
quotation = record
  { Box = □_; ⌜_⌝ = ⌜_⌝; quote-injective = quote-injective
  ; app-code = app-code; app-quote = app-quote }

fixedPoints : Structures.IntensionalFixedPoints quotation
fixedPoints = record { gfix = gfix; unfold = gfix-spec; igfix = igfix; igfix-quote = igfix-quote }
