/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

inductive VPLetter
  | call
  | int
  | ret
  deriving DecidableEq

structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  kind : α → VPLetter
  start : Set σ
  accept : Set σ
  call : σ → α → Set (σ × Γ)
  int : σ → α → Set σ
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

end VPA

namespace Language

variable {α : Type*}

def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

end Language

namespace VPLGroups

variable {G : Type*} [Group G]

def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

def IsSymmetric {X : Set G} (kind : X × Bool → VPLetter) : Prop :=
  (∀ a, kind a = .call → ¬IsOfFinOrder (letterVal a)) ∧
    (∀ a, kind a = .call → kind (letterInv a) = .ret) ∧
    (∀ a, kind a = .ret → kind (letterInv a) = .call)

end VPLGroups

namespace VPLGroups

theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric {G : Type*} [Group G]
    (X : Set G) (hX : X.Finite) (hgen : Subgroup.closure X = ⊤)
    (kind : X × Bool → VPLetter) (hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular := by
  sorry

end VPLGroups
