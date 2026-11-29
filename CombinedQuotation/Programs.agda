module CombinedQuotation.Programs where

-- A simply typed language of tree programs. Bracket abstraction compiles its
-- lambdas to closed System F terms and gives a directed computation rule.
import Data.Product as P
open import SystemF
open —↠-Reasoning
open import SystemF.Applicative using (module Combinators)
import SystemF.ChurchTree as C
import SystemF.Product as Pair
open C using (Closed; Tree; leaf; fork; Code; encode)

infixr 6 _⇛_
infixr 7 _⊗_
data Sort : Set where
  tree : Sort
  term : Type ∅ → Sort
  _⇛_ _⊗_ : Sort → Sort → Sort

variable D E F : Sort

Ty : Sort → Type ∅
Ty tree = Code
Ty (term A) = A
Ty (D ⇛ E) = Ty D ⇒ Ty E
Ty (D ⊗ E) = Ty D Pair.× Ty E

Val : Sort → Set
Val tree = Tree
Val (term A) = Closed A
Val (D ⇛ E) = Val D → Val E
Val (D ⊗ E) = Val D P.× Val E

Real : (D : Sort) → Closed (Ty D) → Val D → Set
Real tree t x = t —↠ encode x
Real (term A) t m = t —↠ m
Real (D ⇛ E) t f = ∀ {u x} → Real D u x → Real E (t · u) (f x)
Real (D ⊗ E) t (x P., y) = P.∃₂ λ u v → (t —↠ Pair.pair u v) P.× Real D u x P.× Real E v y

expand : ∀ D {t u x} → t —↠ u → Real D u x → Real D t x
expand tree r h = —↠-trans r h
expand (term _) r h = —↠-trans r h
expand (D ⇛ E) r h a = expand E (·-congₗ r) (h a)
expand (D ⊗ E) r (u P., v P., s P., a P., b) = u P., v P., —↠-trans r s P., a P., b

data Ctx : Set where
  ε : Ctx
  _▹_ : Ctx → Sort → Ctx
infixl 4 _▹_
variable G H : Ctx

data Ix : Ctx → Sort → Set where
  z : Ix (G ▹ D) D
  s : Ix G D → Ix (G ▹ E) D

Env : (Sort → Set) → Ctx → Set
Env V G = ∀ {D} → Ix G D → V D

extend : ∀ {V G D} → Env V G → V D → Env V (G ▹ D)
extend ρ x z = x
extend ρ x (s v) = ρ v

infixl 8 _∙ᶜ_ _∙ˢ_
data Core (G : Ctx) : Sort → Set where
  use : Closed (Ty D) → Core G D
  var : Ix G D → Core G D
  _∙ᶜ_ : Core G (D ⇛ E) → Core G D → Core G E

run : Core G D → Env (λ X → Closed (Ty X)) G → Closed (Ty D)
run (use c) ρ = c
run (var v) ρ = ρ v
run (f ∙ᶜ a) ρ = run f ρ · run a ρ

abstract₁ : Core (G ▹ D) E → Core G (D ⇛ E)
abstract₁ {E = E} (use c) = use (ƛ ƛ ` S Z) ∙ᶜ use {D = E} c
abstract₁ (var z) = use (ƛ ` Z)
abstract₁ (var (s v)) = use (ƛ ƛ ` S Z) ∙ᶜ var v
abstract₁ (f ∙ᶜ a) = use Combinators.s ∙ᶜ abstract₁ f ∙ᶜ abstract₁ a

abstract-β : (e : Core (G ▹ D) E) (ρ : Env (λ X → Closed (Ty X)) G) (x : Closed (Ty D))
  → run (abstract₁ e) ρ · x —↠ run e (extend ρ x)
abstract-β (use c) ρ x = Combinators.k-β c x
abstract-β (var z) ρ x = step _ β-ƛ (done _)
abstract-β (var (s v)) ρ x = Combinators.k-β (ρ v) x
abstract-β (f ∙ᶜ a) ρ x =
  begin
    run (abstract₁ (f ∙ᶜ a)) ρ · x
  —↠⟨ Combinators.s-β _ _ x ⟩
    (run (abstract₁ f) ρ · x) · (run (abstract₁ a) ρ · x)
  —↠⟨ ·-congₗ (abstract-β f ρ x) ⟩
    run f (extend ρ x) · (run (abstract₁ a) ρ · x)
  —↠⟨ ·-congᵣ (abstract-β a ρ x) ⟩
    run (f ∙ᶜ a) (extend ρ x)
  ∎

data Expr (G : Ctx) : Sort → Set where
  constant : (x : Val D) (t : Closed (Ty D)) → Real D t x → Expr G D
  v : Ix G D → Expr G D
  _∙ˢ_ : Expr G (D ⇛ E) → Expr G D → Expr G E
  lam : Expr (G ▹ D) E → Expr G (D ⇛ E)

value : Expr G D → Env Val G → Val D
value (constant x _ _) ρ = x
value (v i) ρ = ρ i
value (f ∙ˢ a) ρ = value f ρ (value a ρ)
value (lam e) ρ x = value e (extend ρ x)

compile : Expr G D → Core G D
compile (constant _ t _) = use t
compile (v i) = var i
compile (f ∙ˢ a) = compile f ∙ᶜ compile a
compile (lam e) = abstract₁ (compile e)

sound : (e : Expr G D) (ρ : Env (λ X → Closed (Ty X)) G) (η : Env Val G)
  → (∀ {X} (i : Ix G X) → Real X (ρ i) (η i)) → Real D (run (compile e) ρ) (value e η)
sound (constant _ _ h) ρ η hs = h
sound (v i) ρ η hs = hs i
sound (f ∙ˢ a) ρ η hs = sound f ρ η hs (sound a ρ η hs)
sound (lam {E = E} e) ρ η hs {u} {x} h = expand E (abstract-β (compile e) ρ u)
  (sound e (extend ρ u) (extend η x) λ { z → h ; (s i) → hs i })

denote : Expr ε D → Val D
denote e = value e (λ ())

program : Expr ε D → Closed (Ty D)
program e = run (compile e) (λ ())

correct : (e : Expr ε D) → Real D (program e) (denote e)
correct e = sound e (λ ()) (λ ()) (λ ())

global : Expr ε D → Expr G D
global e = constant (denote e) (program e) (correct e)

lit : Tree → Expr G tree
lit t = constant t (encode t) (done _)

node : Expr G tree → Expr G tree → Expr G tree
node l r = constant fork C.branch branch-real ∙ˢ l ∙ˢ r
  where
    branch-real : Real (tree ⇛ tree ⇛ tree) C.branch fork
    branch-real {u} {l} a {w} {r} b =
      begin
        C.branch · u · w
      —↠⟨ ·-congₗ (·-congᵣ a) ⟩
        C.branch · encode l · w
      —↠⟨ ·-congᵣ b ⟩
        C.branch · encode l · encode r
      —↠⟨ C.branch-β l r ⟩
        encode (fork l r)
      ∎

tuple : Expr G D → Expr G E → Expr G (D ⊗ E)
tuple {D = D} {E} a b = constant {D = D ⇛ E ⇛ D ⊗ E} P._,_ Pair.pack
  (λ {u} h {v} j → u P., v P., Pair.pack-β u v P., h P., j) ∙ˢ a ∙ˢ b

first : Expr G (D ⊗ E) → Expr G D
first {D = D} {E} p = constant {D = D ⊗ E ⇛ D} P.proj₁ Pair.fst project-real ∙ˢ p
  where
    project-real : Real (D ⊗ E ⇛ D) Pair.fst P.proj₁
    project-real {q} (u P., w P., r P., h P., _) = expand D (begin
        Pair.fst · q
      —↠⟨ ·-congᵣ r ⟩
        Pair.fst · Pair.pair u w
      —↠⟨ Pair.fst-β u w ⟩
        u
      ∎) h

second : Expr G (D ⊗ E) → Expr G E
second {D = D} {E} p = constant {D = D ⊗ E ⇛ E} P.proj₂ Pair.snd project-real ∙ˢ p
  where
    project-real : Real (D ⊗ E ⇛ E) Pair.snd P.proj₂
    project-real {q} (u P., w P., r P., _ P., h) = expand E (begin
        Pair.snd · q
      —↠⟨ ·-congᵣ r ⟩
        Pair.snd · Pair.pair u w
      —↠⟨ Pair.snd-β u w ⟩
        w
      ∎) h

foldTree : ∀ {X : Set} → X → (X → X → X) → Tree → X
foldTree a b leaf = a
foldTree a b (fork l r) = b (foldTree a b l) (foldTree a b r)

-- fold t z b = t [D] z b
fold′ : Expr G tree → Expr G D → Expr G (D ⇛ D ⇛ D) → Expr G D
fold′ {D = D} t a b = constant {D = tree ⇛ D ⇛ (D ⇛ D ⇛ D) ⇛ D}
  (λ t z b → foldTree z b t) (ƛ ` Z ∙ Ty D) fold-real ∙ˢ t ∙ˢ a ∙ˢ b
  where
    fold-real : Real (tree ⇛ D ⇛ (D ⇛ D ⇛ D) ⇛ D) (ƛ ` Z ∙ Ty D) (λ t z b → foldTree z b t)
    fold-real {code} {x} r {u = z′} {x = base} a′ {b′} {b} step′ =
      expand D (begin
          (ƛ ` Z ∙ Ty D) · code · z′ · b′
        —→⟨ ξ-·ₗ (ξ-·ₗ β-ƛ) ⟩
          (code ∙ Ty D) · z′ · b′
        —↠⟨ ·-congₗ (·-congₗ (∙-congₗ r)) ⟩
          (encode x ∙ Ty D) · z′ · b′
        —↠⟨ C.fold-β x z′ b′ ⟩
          C.fold x z′ b′
        ∎) (go x)
      where
        go : (t : Tree) → Real D (C.fold t z′ b′) (foldTree base b t)
        go leaf = a′
        go (fork l r) = step′ (go l) (go r)

lam₂ : Expr (G ▹ D ▹ E) F → Expr G (D ⇛ E ⇛ F)
lam₂ body = lam (lam body)

x₀ : Expr (G ▹ D) D
x₀ = v z
x₁ : Expr (G ▹ D ▹ E) D
x₁ = v (s z)
x₂ : ∀ {J} → Expr (G ▹ D ▹ E ▹ J) D
x₂ = v (s (s z))
x₃ : ∀ {J K} → Expr (G ▹ D ▹ E ▹ J ▹ K) D
x₃ = v (s (s (s z)))

recTree : ∀ {X : Set} → X → (Tree → X → Tree → X → X) → Tree → X
recTree a f leaf = a
recTree a f (fork l r) = f l (recTree a f l) r (recTree a f r)

-- A fold that also supplies the original left and right subtrees.
para : Expr ε D → Expr ε (tree ⇛ D ⇛ tree ⇛ D ⇛ D) → Expr G (tree ⇛ D)
para {D = D} a f = constant {D = tree ⇛ D} (recTree (denote a) (denote f)) (program body) proof
  where
    step′ : Expr ε ((tree ⊗ D) ⇛ (tree ⊗ D) ⇛ (tree ⊗ D))
    step′ = lam₂ (tuple (node (first x₁) (first x₀))
      (global f ∙ˢ first x₁ ∙ˢ second x₁ ∙ˢ first x₀ ∙ˢ second x₀))
    body : Expr ε (tree ⇛ D)
    body = lam (second (fold′ x₀ (tuple (lit leaf) (global a)) (global step′)))
    open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl)
    table : (t : Tree) → foldTree (leaf P., denote a) (denote step′) t ≡ (t P., recTree (denote a) (denote f) t)
    table leaf = refl
    table (fork l r) rewrite table l | table r = refl
    proof : Real (tree ⇛ D) (program body) (recTree (denote a) (denote f))
    proof {x = t} h = Eq.subst (Real D _) (Eq.cong P.proj₂ (table t)) (correct body h)
