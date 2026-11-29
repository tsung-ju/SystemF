module SystemF.Product where

open import SystemF
open import SystemF.Applicative using (systemF)
open import Structures using (Products)
open —↠-Reasoning
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
import SystemF.SyntaxTree as Syntax
open Syntax using (term-tree; view-same; view-sub; view-ren; view-cancel; sub; same; weaken-closed-ren; weaken-closed-sub)

variable
  Δ : TypeContext
  Γ : Context Δ
  A B : Type Δ

infixr 8 _×_
_×_ : Type Δ → Type Δ → Type Δ
X × Y = `∀ ((typeWeaken X ⇒ typeWeaken Y ⇒ ` Z) ⇒ ` Z)

pair : Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ B → Δ ؛ Γ ⊢ A × B
pair m n = Λ ƛ (` Z · rename S_ (⊢-typeRename S_ m) · rename S_ (⊢-typeRename S_ n))

-- Equality of Church pairs reflects equality of their second fields.
pair-snd-injective : ∀ {X Y} {m m′ : Closed X} (n n′ : Closed Y) → pair m n ≡ pair m′ n′ → n ≡ n′
pair-snd-injective {m = m} {m′} n n′ h = Syntax.unpack (Syntax.term-tree-injective n n′
  (trans (sym (read-pair m n)) (trans (cong read-field h) (read-pair m′ n′))))
  where
    open import SystemF.ChurchTree using (Tree; leaf)
    read-field : ∀ {T} → Closed T → Tree
    read-field (Λ (ƛ (_ · field′))) = term-tree field′
    read-field _ = leaf

    read-pair : ∀ {X Y} (a : Closed X) (b : Closed Y) → read-field (pair a b) ≡ term-tree b
    read-pair a b = trans (Syntax.embed-tree _ S_) (Syntax.weaken-tree b)

pack : Closed (A ⇒ B ⇒ A × B)
pack = ƛ ƛ Λ ƛ (` Z · ` S S Z · ` S Z)

pack-β : (m : Closed A) (n : Closed B) → pack · m · n —↠ pair m n
pack-β m n =
  begin
    pack · m · n
  —→⟨ ξ-·ₗ β-ƛ ⟩
    ((ƛ Λ ƛ (` Z · ` S S Z · ` S Z)) [ m ]) · n
  —→⟨ β-ƛ ⟩
    Λ ƛ (` Z · subst σ (rename S_ (⊢-typeRename S_ (rename S_ m))) · rename S_ (⊢-typeRename S_ n))
  ≡⟨ cong (λ e → Λ ƛ (` Z · e · rename S_ (⊢-typeRename S_ n))) left ⟩
    pair m n
  ∎
  where
    u = ⊢-typeRename S_ m
    σ = exts (exts' (Z↦ n))

    left : subst σ (rename S_ (⊢-typeRename S_ (rename S_ m))) ≡ rename S_ u
    left = trans (cong (λ t → subst σ (rename S_ t)) (weaken-closed-ren S_ m))
      (trans (cong (subst σ) (sym (rename-∘ S_ S_ u))) (trans (sym (subst-∘ σ (λ x → S (S x)) u))
      (trans (subst-cong (λ ()) u) (trans (subst-∘ `_ S_ u) (subst-` (rename S_ u))))))

-- Instantiate the pair at its consumer's result type.
select : ∀ {X Y R : Type ∅} {Γ : Context ∅} → ∅ ؛ Γ ⊢ X × Y → ∅ ؛ Γ ⊢ (X ⇒ Y ⇒ R) ⇒ R
select {X} {Y} {R} {Γ} p = P.subst (∅ ؛ Γ ⊢_) eq (p ∙ R)
  where eq = cong₂ (λ x y → (x ⇒ y ⇒ R) ⇒ R) (typeSubst-Z↦ₜ-typeWeaken R X) (typeSubst-Z↦ₜ-typeWeaken R Y)

expose : ∀ {X Y R : Type ∅} → Closed (X × Y ⇒ (X ⇒ Y ⇒ R) ⇒ R)
expose = ƛ select (` Z)

instantiate : (R : Type ∅) → Closed A → Closed (typeWeaken A [ R ]ₜ)
instantiate R m = ⊢-typeSubst (Z↦ₜ R) (⊢-typeRename S_ m)

instantiate-tree : (R : Type ∅) (m : Closed A) → term-tree (instantiate R m) ≡ term-tree m
instantiate-tree R m = trans (sym (view-same _)) (trans (view-sub same (Z↦ₜ R) _)
  (trans (view-ren (sub (Z↦ₜ R) same) S_ m) (view-cancel S_ (Z↦ₜ R) (λ _ → refl) m)))

raw-select : ∀ {X Y R : Type ∅} (m : Closed X) (n : Closed Y)
  (k : Closed ((typeWeaken X [ R ]ₜ) ⇒ (typeWeaken Y [ R ]ₜ) ⇒ R))
  → (pair m n ∙ R) · k —↠ k · instantiate R m · instantiate R n
raw-select {X} {Y} {R} m n k =
  begin
    (pair m n ∙ R) · k
  —→⟨ ξ-·ₗ β-Λ ⟩
    ((ƛ ` Z · rename S_ (⊢-typeRename S_ m) · rename S_ (⊢-typeRename S_ n)) [[ R ]]) · k
  —→⟨ β-ƛ ⟩
    k · inst-field m · inst-field n
  ≡⟨ cong₂ (λ u v → k · u · v) (field-β m) (field-β n) ⟩
    k · instantiate R m · instantiate R n
  ∎
  where
    H = typeWeaken X ⇒ typeWeaken Y ⇒ ` Z
    inst-field : ∀ {T} → Closed T → Closed (typeWeaken T [ R ]ₜ)
    inst-field a = rename (ext (ctxSubst-Z↦ₜ-ctxWeaken {Γ = ∅} R))
      (⊢-typeSubst (Z↦ₜ R) (rename (S_ {B = H}) (⊢-typeRename S_ a))) [ k ]

    field-β : ∀ {T} (a : Closed T) → inst-field a ≡ instantiate R a
    field-β a rewrite weaken-closed-sub {B = H} (Z↦ₜ R) (⊢-typeRename S_ a) =
      trans (cong (_[ k ]) (sym (rename-∘ _ S_ u))) (trans (sym (subst-∘ (Z↦ k) _ u))
      (trans (subst-cong (λ ()) u) (subst-` u)))
      where u = instantiate R a

expose-β : ∀ {X Y R} (m : Closed X) (n : Closed Y) (k : Closed (X ⇒ Y ⇒ R))
  → expose · pair m n · k —↠ k · m · n
expose-β {X} {Y} {R} m n k = transport (typeSubst-Z↦ₜ-typeWeaken R X) (typeSubst-Z↦ₜ-typeWeaken R Y)
  (` Z ∙ R) (instantiate R m) (instantiate R n) (instantiate-tree R m) (instantiate-tree R n) (raw-select m n)
  where
    transport : ∀ {U V} (p : U ≡ X) (q : V ≡ Y)
      (body : ∅ ؛ ∅ , X × Y ⊢ (U ⇒ V ⇒ R) ⇒ R)
      (u : Closed U) (v : Closed V) → term-tree u ≡ term-tree m → term-tree v ≡ term-tree n
      → ((f : Closed (U ⇒ V ⇒ R)) → (body [ pair m n ]) · f —↠ f · u · v)
      → (ƛ P.subst (∅ ؛ ∅ , X × Y ⊢_) (cong₂ (λ a b → (a ⇒ b ⇒ R) ⇒ R) p q) body) · pair m n · k —↠ k · m · n
    transport refl refl body u v eu ev h =
      begin
        (ƛ body) · pair m n · k
      —→⟨ ξ-·ₗ β-ƛ ⟩
        (body [ pair m n ]) · k
      —↠⟨ h k ⟩
        k · u · v
      ≡⟨ cong₂ (λ a b → k · a · b) (Syntax.unpack (Syntax.term-tree-injective u m eu))
                                   (Syntax.unpack (Syntax.term-tree-injective v n ev)) ⟩
        k · m · n
      ∎

project : ∀ {X Y R} → Closed (X ⇒ Y ⇒ R) → Closed (X × Y ⇒ R)
project f = ƛ rename S_ expose · ` Z · rename S_ f

project-β : ∀ {X Y R} (f : Closed (X ⇒ Y ⇒ R)) (m : Closed X) (n : Closed Y)
  → project f · pair m n —↠ f · m · n
project-β f m n =
  begin
    project f · p
  —→⟨ β-ƛ ⟩
    (rename S_ expose [ p ]) · p · (rename S_ f [ p ])
  ≡⟨ cong₂ (λ e g → e · p · g) (cancel expose p) (cancel f p) ⟩
    expose · p · f
  —↠⟨ expose-β m n f ⟩
    f · m · n
  ∎
  where p = pair m n

fst : ∀ {X Y} → Closed (X × Y ⇒ X)
fst = project (ƛ ƛ ` S Z)

snd : ∀ {X Y} → Closed (X × Y ⇒ Y)
snd = project (ƛ ƛ ` Z)

fst-β : ∀ {X Y} (m : Closed X) (n : Closed Y) → fst · pair m n —↠ m
fst-β m n =
  begin
    fst · pair m n
  —↠⟨ project-β (ƛ ƛ ` S Z) m n ⟩
    (ƛ ƛ ` S Z) · m · n
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ rename S_ m) · n
  —→⟨ β-ƛ ⟩
    rename S_ m [ n ]
  ≡⟨ cancel m n ⟩
    m
  ∎

snd-β : ∀ {X Y} (m : Closed X) (n : Closed Y) → snd · pair m n —↠ n
snd-β m n =
  begin
    snd · pair m n
  —↠⟨ project-β (ƛ ƛ ` Z) m n ⟩
    (ƛ ƛ ` Z) · m · n
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ ` Z) · n
  —→⟨ β-ƛ ⟩
    n
  ∎

products : Products systemF
products = record
  { _×_ = _×_; pair = pair; pack = pack; fst = fst; snd = snd
  ; pack-β = pack-β; fst-β = fst-β; snd-β = snd-β }
