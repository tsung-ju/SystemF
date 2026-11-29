module CombinedQuotation.Realizability where

open import Data.Empty using (⊥)
open import Data.Product using (Σ; _×_) renaming (_,_ to _,ₚ_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl)
open import SystemF
import ChurchEncoding as C
import CombinedQuotation as Q
import CombinedQuotation.Interactions as I

variable A B : Type ∅

-- R specifies what the payload represents. For an indexed relation, fix its
-- semantic value first. Each box records the actual term quoted at that layer.
Pred : Type ∅ → Set₁
Pred A = Closed A → Set

ExpansionClosed : Pred A → Set
ExpansionClosed R = ∀ {m n} → m —↠ n → R n → R m

infixr 6 _⇒ᴿ_
_⇒ᴿ_ : Pred A → Pred B → Pred (A ⇒ B)
(R ⇒ᴿ R′) f = ∀ {u} → R u → R′ (f · u)

Box : (Closed A → Closed B) → Pred A → Pred B
Box {A} quote′ R q = Σ (Closed A) λ m → (q —↠ quote′ m) × R m

□ᴿ : Pred A → Pred (C.□ A)
□ᴿ = Box C.⌜_⌝

⊠ᴿ : Pred A → Pred (Q.⊠ A)
⊠ᴿ = Box Q.`quote

-- For □⊠ the witnesses are q —↠ ⌜p⌝, p —↠ Q(m), and R m.
-- For ⊠□ they are q —↠ Q(c), c —↠ ⌜m⌝, and R m.
box-expand : (quote′ : Closed A → Closed B) (R : Pred A) → ExpansionClosed (Box quote′ R)
box-expand quote′ R steps (m ,ₚ outer ,ₚ r) = m ,ₚ —↠-trans steps outer ,ₚ r

forget-tracks : {R : Pred A} → (⊠ᴿ R ⇒ᴿ □ᴿ R) Q.forget
forget-tracks (m ,ₚ h ,ₚ r) = m ,ₚ —↠-trans (·-congᵣ h) (Q.forget-quote m) ,ₚ r

box-code-tracks : {R : Pred A} → (□ᴿ R ⇒ᴿ ⊠ᴿ (□ᴿ R)) (I.box-code A)
box-code-tracks {A} (m ,ₚ h ,ₚ r) = C.⌜ m ⌝ ,ₚ —↠-trans (·-congᵣ h) (I.box-code-β A (C.term-tree m))
  ,ₚ (m ,ₚ done _ ,ₚ r)

code-box-tracks : {R : Pred A} → (□ᴿ R ⇒ᴿ □ᴿ (⊠ᴿ R)) (I.code-box A)
code-box-tracks (m ,ₚ h ,ₚ r) = Q.`quote m ,ₚ —↠-trans (·-congᵣ h) (I.code-box-β m) ,ₚ (m ,ₚ done _ ,ₚ r)

swap-⊠□-tracks : {R : Pred A} → (⊠ᴿ (□ᴿ R) ⇒ᴿ □ᴿ (⊠ᴿ R)) (I.swap-⊠□ A)
swap-⊠□-tracks (c ,ₚ outer ,ₚ (m ,ₚ inner ,ₚ r)) =
  Q.`quote m ,ₚ I.swap-⊠□-reduces m outer inner ,ₚ (m ,ₚ done _ ,ₚ r)

unquote-under-code-tracks : {R : Pred A} → ExpansionClosed R
  → (□ᴿ (⊠ᴿ R) ⇒ᴿ □ᴿ R) (I.unquote-under-code A)
unquote-under-code-tracks expand (p ,ₚ outer ,ₚ (m ,ₚ inner ,ₚ r)) =
  Q.`unquote · p ,ₚ —↠-trans (·-congᵣ outer) (I.unquote-under-code-β p)
  ,ₚ expand (I.unquote-payload p m inner) r

-- This reverse tracker preserves the represented value by deferring evaluation.
-- Its quoted payload is the application of unquote to p, including that redex.
defer-unquote-tracks : {R : Pred A} → ExpansionClosed R
  → (□ᴿ (⊠ᴿ R) ⇒ᴿ ⊠ᴿ (□ᴿ R)) (I.defer-unquote A)
defer-unquote-tracks expand (p ,ₚ outer ,ₚ (m ,ₚ inner ,ₚ r)) =
  C.⌜ Q.`unquote · p ⌝ ,ₚ —↠-trans (·-congᵣ outer) (I.defer-unquote-β p)
  ,ₚ ((Q.`unquote · p) ,ₚ done _ ,ₚ expand (I.unquote-payload p m inner) r)

-- The syntax-directed reverse swap produces a normal, invalid output on a valid input.
module InnerRedex {R : Pred A} (m : Closed A) (r : R m) where
  open I.InnerRedex m

  input-valid : □ᴿ (⊠ᴿ R) C.⌜ P ⌝
  input-valid = P ,ₚ done _ ,ₚ (m ,ₚ payload-β ,ₚ r)

  output-reduction : I.swap-□⊠ A · C.⌜ P ⌝ —↠ Q.`quote (C.encode C.leaf)
  output-reduction = swap-β

  output-invalid : ⊠ᴿ (□ᴿ R) (Q.`quote (C.encode C.leaf)) → ⊥
  output-invalid (c ,ₚ outer ,ₚ (n ,ₚ inner ,ₚ _)) with Q.quote-reduction-injective (C.encode C.leaf) c outer
  ... | refl = leaf-is-not-syntax n (C.encode-injective C.leaf (C.term-tree n) (normal-reduct (C.normal-encode C.leaf) inner))
    where
      leaf-is-not-syntax : ∀ {Δ Γ T} (t : Δ ؛ Γ ⊢ T) → C.leaf ≡ C.term-tree t → ⊥
      leaf-is-not-syntax (` _) ()
      leaf-is-not-syntax (ƛ _) ()
      leaf-is-not-syntax (_ · _) ()
      leaf-is-not-syntax (Λ _) ()
      leaf-is-not-syntax (_ ∙ _) ()

  -- A tracking proof would supply a second, incompatible normal form.
  not-tracking : (∀ {u v w : Closed (Q.⊠ C.Code)} → u —↠ v → u —↠ w → Normal v → Normal w → v ≡ w)
    → (□ᴿ (⊠ᴿ R) ⇒ᴿ ⊠ᴿ (□ᴿ R)) (I.swap-□⊠ A) → ⊥
  not-tracking unique tracks = reject (tracks {C.⌜ P ⌝} input-valid)
    where
      reject : ⊠ᴿ (□ᴿ R) (I.swap-□⊠ A · C.⌜ P ⌝) → ⊥
      reject (c ,ₚ steps ,ₚ inner) = output-invalid (c ,ₚ Eq.subst (Q.`quote (C.encode C.leaf) —↠_) eq (done _) ,ₚ inner)
        where eq = unique output-reduction steps (Q.normal-quote (C.encode C.leaf)) (Q.normal-quote c)

-- Reading the implicit payload at the same stage as the outer box has a limit.
-- An empty atomic predicate on Code refutes Löb for this interpretation of □.
module SameStageLöb where
  Empty : Pred C.Code
  Empty _ = ⊥

  no-box : ∀ {q} → □ᴿ Empty q → ⊥
  no-box (_ ,ₚ _ ,ₚ ())

  step-function : Closed (C.□ C.Code ⇒ C.Code)
  step-function = ƛ ` Z

  boxed-step : □ᴿ (□ᴿ Empty ⇒ᴿ Empty) C.⌜ step-function ⌝
  boxed-step = step-function ,ₚ done _ ,ₚ no-box

  no-löb-tracker : (f : Closed (C.□ (C.□ C.Code ⇒ C.Code) ⇒ C.□ C.Code))
    → (□ᴿ (□ᴿ Empty ⇒ᴿ Empty) ⇒ᴿ □ᴿ Empty) f → ⊥
  no-löb-tracker f tracks = no-box (tracks boxed-step)

-- A staged reading of the same syntax. Even at zero, a Church box carries
-- the code of a closed term of the indicated type. Its semantic obligation
-- starts one stage later. An explicit box checks its payload at the current stage.
module Stages where
  open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n)
  open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n)
  open import Data.Unit using (⊤; tt)

  Family : Type ∅ → Set₁
  Family A = ℕ → Pred A

  Later : Family A → Family A
  Later R zero m = ⊤
  Later R (suc n) m = R n m

  □ˢ : Family A → Family (C.□ A)
  □ˢ R n = □ᴿ (Later R n)

  ⊠ˢ : Family A → Family (Q.⊠ A)
  ⊠ˢ R n = ⊠ᴿ (R n)

  infixr 6 _⇒ˢ_
  _⇒ˢ_ : Family A → Family B → Family (A ⇒ B)
  (R ⇒ˢ R′) n f = ∀ k → k ≤ n → (R k ⇒ᴿ R′ k) f

  Stable : Family A → Set
  Stable R = ∀ n → ExpansionClosed (R n)

  forget-valid : {R : Family A} → (∀ n {m} → R (suc n) m → R n m)
    → ∀ n → (⊠ˢ R n ⇒ᴿ □ˢ R n) Q.forget
  forget-valid down zero (m ,ₚ h ,ₚ r) = m ,ₚ —↠-trans (·-congᵣ h) (Q.forget-quote m) ,ₚ tt
  forget-valid down (suc n) (m ,ₚ h ,ₚ r) = m ,ₚ —↠-trans (·-congᵣ h) (Q.forget-quote m) ,ₚ down n r

  box-code-valid : {R : Family A} → ∀ n → (□ˢ R n ⇒ᴿ ⊠ˢ (□ˢ R) n) (I.box-code A)
  box-code-valid {R = R} n = box-code-tracks {R = Later R n}

  code-box-valid : {R : Family A} → ∀ n → (□ˢ R n ⇒ᴿ □ˢ (⊠ˢ R) n) (I.code-box A)
  code-box-valid zero (m ,ₚ h ,ₚ _) = Q.`quote m ,ₚ —↠-trans (·-congᵣ h) (I.code-box-β m) ,ₚ tt
  code-box-valid {R = R} (suc n) = code-box-tracks {R = R n}

  swap-⊠□-valid : {R : Family A} → ∀ n → (⊠ˢ (□ˢ R) n ⇒ᴿ □ˢ (⊠ˢ R) n) (I.swap-⊠□ A)
  swap-⊠□-valid zero (c ,ₚ outer ,ₚ (m ,ₚ inner ,ₚ _)) = Q.`quote m ,ₚ I.swap-⊠□-reduces m outer inner ,ₚ tt
  swap-⊠□-valid {R = R} (suc n) = swap-⊠□-tracks {R = R n}

  defer-unquote-valid : {R : Family A} → Stable R
    → ∀ n → (□ˢ (⊠ˢ R) n ⇒ᴿ ⊠ˢ (□ˢ R) n) (I.defer-unquote A)
  defer-unquote-valid stable zero (p ,ₚ outer ,ₚ _) =
    C.⌜ Q.`unquote · p ⌝ ,ₚ —↠-trans (·-congᵣ outer) (I.defer-unquote-β p)
    ,ₚ ((Q.`unquote · p) ,ₚ done _ ,ₚ tt)
  defer-unquote-valid {R = R} stable (suc n) = defer-unquote-tracks {R = R n} (stable n)

  -- The fixed point at suc n can use its own code with the payload verified at n.
  löb-valid : {R : Family A} → Stable R
    → ∀ n → (□ˢ (□ˢ R ⇒ˢ R) n ⇒ᴿ □ˢ R n) (C.igfix A)
  löb-valid stable zero (f ,ₚ h ,ₚ _) = C.gfix f ,ₚ —↠-trans (·-congᵣ h) (C.igfix-quote f) ,ₚ tt
  löb-valid {A} {R} stable (suc n) (f ,ₚ h ,ₚ tracks) =
    C.gfix f ,ₚ —↠-trans (·-congᵣ h) (C.igfix-quote f) ,ₚ fixed n tracks
    where
      fixed : ∀ k → (□ˢ R ⇒ˢ R) k f → R k (C.gfix f)
      fixed zero g = stable zero (C.gfix-spec f) (g zero z≤n (C.gfix f ,ₚ done _ ,ₚ tt))
      fixed (suc k) g = stable (suc k) (C.gfix-spec f)
        (g (suc k) ≤-refl (C.gfix f ,ₚ done _ ,ₚ fixed k (λ j p → g j (m≤n⇒m≤1+n p))))

  -- At stage zero the code is typed, even when its payload predicate is empty.
  no-mixed-reflection : (f : Closed (Q.⊠ (C.□ C.Code) ⇒ C.Code))
    → (⊠ˢ (□ˢ (λ _ → SameStageLöb.Empty)) zero ⇒ᴿ SameStageLöb.Empty) f → ⊥
  no-mixed-reflection f tracks = tracks
    (C.⌜ m ⌝ ,ₚ done (Q.`quote C.⌜ m ⌝) ,ₚ (m ,ₚ done C.⌜ m ⌝ ,ₚ tt))
    where m = C.encode C.leaf
