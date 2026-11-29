module CombinedQuotation.Guard where

open import CombinedQuotation.Programs
open import SystemF
import SystemF.SyntaxTree as Syntax
import ChurchEncoding as C
import SelfInterpreter as E
open C using (Tree; leaf; fork; Code; number; tag; term-tree; type-tree; term-index; type-index; Closed; ⌜_⌝)
open import Data.Nat using (ℕ; zero; suc)
import Data.Product as P
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂; trans; sym)
open import Function using (_∘_)

variable
  Δ Θ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

leftT rightT : Tree → Tree
leftT leaf = leaf
leftT (fork l r) = l
rightT leaf = leaf
rightT (fork l r) = r

left right : Expr G tree → Expr G tree
left t = constant {D = tree ⇛ tree} leftT (program get) law ∙ˢ t
  where
    get : Expr ε (tree ⇛ tree)
    get = para (lit leaf) (lam₂ (lam₂ x₃))
    law : Real (tree ⇛ tree) (program get) leftT
    law {x = leaf} h = correct get h
    law {x = fork l r} h = correct get h
right t = constant {D = tree ⇛ tree} rightT (program get) law ∙ˢ t
  where
    get : Expr ε (tree ⇛ tree)
    get = para (lit leaf) (lam₂ (lam₂ x₁))
    law : Real (tree ⇛ tree) (program get) rightT
    law {x = leaf} h = correct get h
    law {x = fork l r} h = correct get h

chooseLeaf : ∀ {X : Set} → Tree → X → X → X
chooseLeaf leaf l r = l
chooseLeaf (fork _ _) l r = r

case-leaf : Expr G tree → Expr G D → Expr G D → Expr G D
case-leaf {D = D} t l r = constant {D = tree ⇛ D ⇛ D ⇛ D} chooseLeaf (program choice) law ∙ˢ t ∙ˢ l ∙ˢ r
  where
    choice : Expr ε (tree ⇛ D ⇛ D ⇛ D)
    choice = lam (lam₂ (fold′ x₂ x₁ (lam₂ x₂)))
    law : Real (tree ⇛ D ⇛ D ⇛ D) (program choice) chooseLeaf
    law {x = leaf} h a b = correct choice h a b
    law {x = fork l r} h a b = correct choice h a b

tag′ : ℕ → Expr G tree → Expr G tree
tag′ n t = node (lit (number n)) t

-- For a tagged node (tag, payload) supply the original payload and the
-- recursive results for the payload and its two immediate children.
Algebra : Sort → Sort
Algebra D = tree ⇛ tree ⇛ D ⇛ D ⇛ D ⇛ D

Table : Set → Set
Table X = X P.× (X P.× X)

table : ∀ {X : Set} → X → (Tree → Tree → X → X → X → X) → Tree → Table X
table a f leaf = a P., a P., a
table a f (fork l r) = f l r (P.proj₁ rs) (P.proj₁ (P.proj₂ rs)) (P.proj₂ (P.proj₂ rs))
                       P., P.proj₁ (table a f l) P., P.proj₁ rs
  where rs = table a f r

tag-fold : Expr ε D → Expr ε (Algebra D) → Expr G (tree ⇛ D)
tag-fold {D = D} base algebra = constant {D = tree ⇛ D} (P.proj₁ ∘ tab) (program loop) law
  where
    tab = table (denote base) (denote algebra)
    State = D ⊗ (D ⊗ D)
    initial : Expr ε State
    initial = tuple base (tuple base base)
    step′ : Expr ε (tree ⇛ State ⇛ tree ⇛ State ⇛ State)
    step′ = lam₂ (lam₂ (tuple
      (global algebra ∙ˢ x₃ ∙ˢ x₁ ∙ˢ first x₀ ∙ˢ first (second x₀) ∙ˢ second (second x₀))
      (tuple (first x₂) (first x₀))))
    loop : Expr ε (tree ⇛ D)
    loop = lam (first (para initial step′ ∙ˢ x₀))
    agree : (t : Tree) → recTree (denote initial) (denote step′) t ≡ tab t
    agree leaf = refl
    agree (fork l r) rewrite agree l | agree r = refl
    law : Real (tree ⇛ D) (program loop) (P.proj₁ ∘ tab)
    law {x = t} h = Eq.subst (Real D _) (cong P.proj₁ (agree t)) (correct loop h)

TyEnv = tree ⇛ tree

-- Extend a function on indices with a new zero case and a map on its tail.
cons-env : Expr G tree → Expr G TyEnv → Expr G TyEnv
cons-env a env = global cons′ ∙ˢ a ∙ˢ env
  where
    cons′ : Expr ε (tree ⇛ TyEnv ⇛ TyEnv)
    cons′ = lam (lam₂ (case-leaf x₀ x₂ (x₁ ∙ˢ right x₀)))

succ′ : Expr G tree → Expr G tree
succ′ = node (lit leaf)

-- Both type renaming and type substitution traverse the same four constructors.
-- The caller specifies how to render a variable and how to lift the environment.
type-map : Expr ε (tree ⇛ tree) → Expr ε (TyEnv ⇛ TyEnv) → Expr G (tree ⇛ TyEnv ⇛ tree)
type-map variable′ lift′ = tag-fold (lam (lit leaf)) algebra
  where
    algebra : Expr ε (Algebra (TyEnv ⇛ tree))
    algebra = lam (lam (lam (lam (lam (lam body)))))
      where
        code = v (s (s (s (s (s z)))))
        payload = v (s (s (s (s z))))
        body = case-leaf code (global variable′ ∙ˢ (x₀ ∙ˢ payload))
          (case-leaf (right code) (tag′ 1 (node (x₂ ∙ˢ x₀) (x₁ ∙ˢ x₀)))
          (case-leaf (right (right code)) (lit (tag 2 leaf)) (tag′ 3 (x₃ ∙ˢ (global lift′ ∙ˢ x₀)))))

rename-type : Expr G (tree ⇛ TyEnv ⇛ tree)
rename-type = type-map (lam (tag′ 0 x₀))
  (lam (cons-env (lit leaf) (lam (succ′ (x₁ ∙ˢ x₀)))))

weaken-type : Expr G tree → Expr G tree
weaken-type t = rename-type ∙ˢ t ∙ˢ lam (succ′ x₀)

subst-type : Expr G (tree ⇛ TyEnv ⇛ tree)
subst-type = type-map (lam x₀)
  (lam (cons-env (lit (C.var-tree 0)) (lam (weaken-type (x₁ ∙ˢ x₀)))))

instantiate-type : Expr G tree → Expr G tree → Expr G tree
instantiate-type t a = subst-type ∙ˢ t ∙ˢ cons-env a (lam (tag′ 0 x₀))

rename-var : (env : Tree → Tree) (i : Tree) → denote rename-type (tag 0 i) env ≡ tag 0 (env i)
rename-var env i = refl

rename-type-correct : (T : Type Δ) (ρ : TypeRename Δ Θ) (env : Tree → Tree)
  → (∀ x → env (number (type-index x)) ≡ number (type-index (ρ x)))
  → denote rename-type (type-tree T) env ≡ type-tree (typeRename ρ T)
rename-type-correct (` x) ρ env h = trans (rename-var env _) (cong (tag 0) (h x))
rename-type-correct (T ⇒ U) ρ env h = cong (tag 1) (cong₂ fork
  (rename-type-correct T ρ env h) (rename-type-correct U ρ env h))
rename-type-correct `⊥ ρ env h = refl
rename-type-correct (`∀ T) ρ env h = cong (tag 3) (rename-type-correct T (typeExt ρ) (denote (lam (cons-env (lit leaf) (lam (succ′ (x₁ ∙ˢ x₀)))) ) env)
  λ { Z → refl ; (S x) → cong (fork leaf) (h x) })

weaken-type-correct : (T : Type Δ) → denote (lam (weaken-type x₀)) (type-tree T) ≡ type-tree (typeWeaken T)
weaken-type-correct T = rename-type-correct T S_ (fork leaf) (λ _ → refl)

subst-type-correct : (T : Type Δ) (σ : TypeSubst Δ Θ) (env : Tree → Tree)
  → (∀ x → env (number (type-index x)) ≡ type-tree (σ x))
  → denote subst-type (type-tree T) env ≡ type-tree (typeSubst σ T)
subst-type-correct (` x) σ env h = h x
subst-type-correct (T ⇒ U) σ env h = cong (tag 1) (cong₂ fork
  (subst-type-correct T σ env h) (subst-type-correct U σ env h))
subst-type-correct `⊥ σ env h = refl
subst-type-correct (`∀ T) σ env h = cong (tag 3) (subst-type-correct T (typeExts σ) (denote (lam (cons-env (lit (C.var-tree 0)) (lam (weaken-type (x₁ ∙ˢ x₀))))) env)
  λ { Z → refl ; (S x) → trans (cong (denote (lam (weaken-type x₀))) (h x)) (weaken-type-correct (σ x)) })

instantiate-correct : (T : Type (Δ ,·)) (U : Type Δ) →
  denote (lam₂ (instantiate-type x₁ x₀)) (type-tree T) (type-tree U) ≡ type-tree (T [ U ]ₜ)
instantiate-correct T U = subst-type-correct T (Z↦ₜ U) (denote (lam (cons-env x₀ (lam (tag′ 0 x₀)))) (type-tree U)) λ { Z → refl ; (S x) → refl }

-- The result contains the synthesized type and the guarded syntax of the term.
-- The identity variable has index d after crossing d term binders.
Result = TyEnv ⇛ tree ⇛ tree ⊗ tree

app′ : Expr G tree → Expr G tree → Expr G tree
app′ f a = tag′ 2 (node f a)

type-app′ : Expr G tree → Expr G tree → Expr G tree
type-app′ f t = tag′ 4 (node f t)

term-algebra : Expr ε (Algebra Result)
term-algebra = lam (lam (lam (lam (lam (lam₂ body)))))
  where
    code = v (s (s (s (s (s (s z))))))
    payload = v (s (s (s (s (s z)))))
    at-payload = v (s (s (s (s z))))
    at-left = x₃
    at-right = x₂
    env = x₁
    depth = x₀
    guard-at = type-app′ (tag′ 0 depth)
    variable-case = tuple (env ∙ˢ payload) (tag′ 0 payload)
    lambda-body = at-right ∙ˢ cons-env (left payload) env ∙ˢ succ′ depth
    lambda-case = tuple (tag′ 1 (node (left payload) (first lambda-body)))
                        (tag′ 1 (node (left payload) (second lambda-body)))
    function = at-left ∙ˢ env ∙ˢ depth
    argument = at-right ∙ˢ env ∙ˢ depth
    apply-case = tuple (right (right (first function)))
      (app′ (app′ (guard-at (first function)) (second function)) (second argument))
    lifted = global (lam₂ (weaken-type (x₁ ∙ˢ x₀))) ∙ˢ env
    type-body = at-payload ∙ˢ lifted ∙ˢ depth
    type-lambda-case = tuple (tag′ 3 (first type-body)) (tag′ 3 (second type-body))
    type-apply-case = tuple (instantiate-type (right (first function)) (right payload))
      (type-app′ (app′ (guard-at (first function)) (second function)) (right payload))
    body = case-leaf code variable-case (case-leaf (right code) lambda-case
      (case-leaf (right (right code)) apply-case
        (case-leaf (right (right (right code))) type-lambda-case type-apply-case)))

guarded : Expr G (tree ⇛ Result)
guarded = tag-fold (lam₂ (tuple (lit leaf) (lit leaf))) term-algebra

pre-tree : Tree → Δ ؛ Γ ⊢ A → Tree
pre-tree d (` x) = C.var-tree (term-index x)
pre-tree d (ƛ_ {A = T} m) = tag 1 (fork (type-tree T) (pre-tree (fork leaf d) m))
pre-tree d (_·_ {A = T} {B = U} f x) = C.app-tree
  (C.app-tree (tag 4 (fork (tag 0 d) (type-tree (T ⇒ U)))) (pre-tree d f)) (pre-tree d x)
pre-tree d (Λ m) = tag 3 (pre-tree d m)
pre-tree d (_∙_ {A = T} f U) = tag 4
  (fork (C.app-tree (tag 4 (fork (tag 0 d) (type-tree (`∀ T)))) (pre-tree d f)) (type-tree U))

EnvTypes : (Γ : Context Δ) → (Tree → Tree) → Set
EnvTypes Γ env = ∀ {T} (x : _ ؛ Γ ∋ T) → env (number (term-index x)) ≡ type-tree T

lift-env : (env : Tree → Tree) → Tree → Tree
lift-env env i = denote (lam (weaken-type x₀)) (env i)

lift-env-correct : (Γ : Context Δ) (env : Tree → Tree) → EnvTypes Γ env → EnvTypes (ctxWeaken Γ) (lift-env env)
lift-env-correct (Γ , T) env h Z = trans (cong (denote (lam (weaken-type x₀))) (h Z)) (weaken-type-correct T)
lift-env-correct (Γ , T) env h (S x) = lift-env-correct Γ (env ∘ fork leaf) (λ y → h (S y)) x

consV : Tree → (Tree → Tree) → Tree → Tree
consV a env = denote (lam₂ (cons-env x₁ x₀)) a env

variableR : Tree → Tree → Tree P.× Tree
variableR i T = T P., tag 0 i

lambdaR : Tree → Tree P.× Tree → Tree P.× Tree
lambdaR T (U P., m) = tag 1 (fork T U) P., tag 1 (fork T m)

applicationR : Tree → Tree P.× Tree → Tree P.× Tree → Tree P.× Tree
applicationR d (T P., f) (_ P., x) = rightT (rightT T) P.,
  C.app-tree (C.app-tree (tag 4 (fork (tag 0 d) T)) f) x

forallR : Tree P.× Tree → Tree P.× Tree
forallR (T P., m) = tag 3 T P., tag 3 m

instantiateR : Tree → Tree → Tree P.× Tree → Tree P.× Tree
instantiateR d U (T P., f) = denote (lam₂ (instantiate-type x₁ x₀)) (rightT T) U P.,
  tag 4 (fork (C.app-tree (tag 4 (fork (tag 0 d) T)) f) U)

analyze : Tree → (Tree → Tree) → Tree → Tree P.× Tree
analyze = denote guarded

-- Unfold one node at a time, including when its children are open terms.
analyze-var : ∀ i env d → analyze (tag 0 i) env d ≡ variableR i (env i)
analyze-var i env d = refl

analyze-lam : ∀ T m env d → analyze (tag 1 (fork T m)) env d ≡ lambdaR T (analyze m (consV T env) (fork leaf d))
analyze-lam T m env d = refl

analyze-app : ∀ f x env d → analyze (C.app-tree f x) env d ≡ applicationR d (analyze f env d) (analyze x env d)
analyze-app f x env d = refl

analyze-forall : ∀ m env d → analyze (tag 3 m) env d ≡ forallR (analyze m (lift-env env) d)
analyze-forall m env d = refl

analyze-inst : ∀ f U env d → analyze (tag 4 (fork f U)) env d ≡ instantiateR d U (analyze f env d)
analyze-inst f U env d = refl

analyze-correct : (m : Δ ؛ Γ ⊢ A) (env : Tree → Tree) (d : Tree) → EnvTypes Γ env
  → analyze (term-tree m) env d ≡ (type-tree A P., pre-tree d m)
analyze-correct (` x) env d h = trans (analyze-var (number (term-index x)) env d) (cong (variableR _) (h x))
analyze-correct (ƛ_ {A = T} m) env d h = trans (analyze-lam (type-tree T) (term-tree m) env d)
  (cong (lambdaR (type-tree T)) (analyze-correct m (consV (type-tree T) env) (fork leaf d)
    λ { Z → refl ; (S x) → h x }))
analyze-correct (f · x) env d h = trans (analyze-app (term-tree f) (term-tree x) env d)
  (cong₂ (applicationR d) (analyze-correct f env d h) (analyze-correct x env d h))
analyze-correct (Λ m) env d h = trans (analyze-forall (term-tree m) env d)
  (cong forallR (analyze-correct m (lift-env env) d (lift-env-correct _ env h)))
analyze-correct (_∙_ {A = T} f U) env d h = trans (analyze-inst (term-tree f) (type-tree U) env d)
  (trans (cong (instantiateR d (type-tree U)) (analyze-correct f env d h))
    (cong (λ t → t P., pre-tree d (f ∙ U)) (instantiate-correct T U)))

prequote-syntax : (m : Δ ؛ Γ ⊢ A) (ρ : Rename Δ (Γ , E.`Id) Γ′) (d : Tree)
  → number (term-index (ρ Z)) ≡ d → (∀ {B} (x : Δ ؛ Γ ∋ B) → term-index (ρ (S x)) ≡ term-index x)
  → term-tree (rename ρ (E.`prequote m)) ≡ pre-tree d m
prequote-syntax (` x) ρ d i h = cong C.var-tree (h x)
prequote-syntax (ƛ_ {A = T} m) ρ d i h = cong (λ t → tag 1 (fork (type-tree T) t))
  (trans (cong term-tree (sym (rename-∘ (ext ρ) E.swapCtx (E.`prequote m))))
    (prequote-syntax m (λ x → ext ρ (E.swapCtx x)) (fork leaf d) (cong (fork leaf) i)
      λ { Z → refl ; (S x) → cong suc (h x) }))
prequote-syntax (f · x) ρ d i h rewrite i | prequote-syntax f ρ d i h | prequote-syntax x ρ d i h = refl
prequote-syntax (Λ m) ρ d i h = cong (tag 3) (prequote-syntax m (ext' ρ) d
  (trans (cong number (Syntax.map-index typeWeaken (ρ Z))) i)
  (Syntax.ext′-index (λ y → ρ (S y)) (λ n → n) h))
prequote-syntax (f ∙ T) ρ d i h rewrite i | prequote-syntax f ρ d i h = refl

guard-program : Expr ε (tree ⇛ tree)
guard-program = lam (tag′ 1 (node (lit (type-tree (E.`Id {Δ = ∅})))
  (second (guarded ∙ˢ x₀ ∙ˢ lam (lit leaf) ∙ˢ lit leaf))))

guard-code : Closed (Code ⇒ Code)
guard-code = program guard-program

analyze-guard : Tree → Tree
analyze-guard = denote guard-program

guard-syntax : (m : Δ ؛ ∅ ⊢ A) → denote guard-program (term-tree m) ≡ term-tree (E.`quote m)
guard-syntax {Δ = Δ} m = cong (λ t → tag 1 (fork (type-tree (E.`Id {Δ = ∅})) t))
  (trans (cong P.proj₂ (analyze-correct m (λ _ → leaf) leaf (λ ()))) (sym body))
  where
    p = E.`prequote m
    identity : Rename Δ (∅ , E.`Id) (∅ , E.`Id)
    identity x = x
    body : term-tree p ≡ pre-tree leaf m
    body = trans (sym (trans (sym (Syntax.view-same _)) (trans (Syntax.view-rename Syntax.same identity (λ _ → refl) p)
      (Syntax.view-same p)))) (prequote-syntax m identity leaf refl (λ ()))

guard-quote : (m : Closed A) → guard-code · ⌜ m ⌝ —↠ ⌜ E.`quote m ⌝
guard-quote m = Eq.subst (λ t → guard-code · ⌜ m ⌝ —↠ C.encode t) (guard-syntax m)
  (correct guard-program (done _))
