/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Visibly pushdown languages in groups (non-symmetric splits)

We prove Theorem 2 of Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*
(arXiv:2604.22375, 2026): if $G$ is a group with generating set $X$, the split `kind` of
$\Sigma = X \cup X^{-1}$ into call, internal, and return letters is not symmetric, and the full
preimage $\pi^{-1}(S)$ of $S \subseteq G$ is a visibly pushdown language over `kind`, then
$\pi^{-1}(S)$ is regular.

*References:*
* [AM04] R. Alur and P. Madhusudan, *Visibly pushdown languages*, Proceedings of the 36th Annual
  ACM Symposium on Theory of Computing (STOC 2004), 202-211,
  https://doi.org/10.1145/1007352.1007390
* [CT26] L. Ciobanu and D. Turaev, *Visibly Pushdown Languages in Groups*,
  https://arxiv.org/abs/2604.22375
-/

@[expose] public section

/-- The role of a letter in a visibly pushdown alphabet. -/
inductive VPLetter
  /-- A call letter pushes a stack symbol. -/
  | call
  /-- An internal letter does not touch the stack. -/
  | int
  /-- A return letter pops a stack symbol. -/
  | ret
  deriving DecidableEq

/-- A nondeterministic visibly pushdown automaton over the alphabet `α`, with states `σ` and stack
symbols `Γ`. The map `kind` splits the alphabet into call, internal and return letters. -/
structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  /-- The role of each letter. -/
  kind : α → VPLetter
  /-- The initial states. -/
  start : Set σ
  /-- The final states. -/
  accept : Set σ
  /-- The transitions on a call letter: the next state and the pushed stack symbol. -/
  call : σ → α → Set (σ × Γ)
  /-- The transitions on an internal letter. -/
  int : σ → α → Set σ
  /-- The transitions on a return letter, given the popped stack symbol, or `none` on the empty
  stack. -/
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

/-- One step of `M` between configurations (state, stack). The head of the list is the top of
the stack. -/
def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

/-- `M.Run c w d` holds when reading the word `w` can take `M` from the configuration `c` to the
configuration `d`. -/
def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

/-- The language of `M`: the words with a run from an initial state and the empty stack to a
final state. -/
def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

@[simp]
theorem run_nil {c d : σ × List Γ} : M.Run c [] d ↔ d = c :=
  Iff.rfl

theorem run_cons {c d : σ × List Γ} {a : α} {w : List α} :
    M.Run c (a :: w) d ↔ ∃ e, M.Step c a e ∧ M.Run e w d :=
  Iff.rfl

theorem run_append {c d : σ × List Γ} {u v : List α} :
    M.Run c (u ++ v) d ↔ ∃ e, M.Run c u e ∧ M.Run e v d := by
  induction u generalizing c with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, run_cons, ih]
    constructor
    · rintro ⟨e, he, f, hf, hd⟩
      exact ⟨f, ⟨e, he, hf⟩, hd⟩
    · rintro ⟨f, ⟨e, he, hf⟩, hd⟩
      exact ⟨e, he, f, hf, hd⟩

theorem mem_accepts {w : List α} :
    w ∈ M.accepts ↔ ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept :=
  Iff.rfl

end VPA

namespace Language

variable {α : Type*}

/-- `L` is a visibly pushdown language over the split `kind` of its alphabet: some visibly
pushdown automaton with this split and finitely many states and stack symbols accepts `L`. -/
def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

end Language

namespace VPLGroups

variable {G : Type*} [Group G]

/-- The group element of a letter of $\Sigma$: `(x, true)` stands for $x$ and `(x, false)` for
$x^{-1}$. -/
def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

/-- The formal inverse of a letter of $\Sigma$. -/
def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

/-- The canonical projection $\pi : \Sigma^* \to G$. -/
def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

/-- The full preimage $\pi^{-1}(S) \subseteq \Sigma^*$ of a set $S \subseteq G$. -/
def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

/-- A split of $\Sigma$ into call, internal and return letters is *symmetric* if every call
letter has infinite order in $G$, the formal inverse of every call letter is a return letter, and
the formal inverse of every return letter is a call letter. -/
def IsSymmetric {X : Set G} (kind : X × Bool → VPLetter) : Prop :=
  (∀ a, kind a = .call → ¬IsOfFinOrder (letterVal a)) ∧
    (∀ a, kind a = .call → kind (letterInv a) = .ret) ∧
    (∀ a, kind a = .ret → kind (letterInv a) = .call)

/-! ### Helper lemmas for word repetition and projection -/

private def repWord {α : Type*} (n : ℕ) (u : List α) : List α :=
  (List.replicate n u).flatten

private lemma repWord_zero {α : Type*} (u : List α) : repWord 0 u = [] := rfl

private lemma repWord_succ {α : Type*} (n : ℕ) (u : List α) :
    repWord (n + 1) u = u ++ repWord n u := rfl

private lemma mem_of_mem_repWord {α : Type*} {n : ℕ} {u : List α} {b : α}
    (hb : b ∈ repWord n u) : b ∈ u := by
  induction n with
  | zero => simp [repWord_zero] at hb
  | succ n ih =>
    rw [repWord_succ, List.mem_append] at hb
    exact hb.elim id ih

private lemma proj_nil (X : Set G) : proj X [] = 1 := by
  simp [proj]

private lemma proj_append (X : Set G) (u v : List (X × Bool)) :
    proj X (u ++ v) = proj X u * proj X v := by
  simp [proj, List.map_append, List.prod_append]

private lemma proj_repWord (X : Set G) (n : ℕ) (u : List (X × Bool)) (hu : proj X u = 1) :
    proj X (repWord n u) = 1 := by
  induction n with
  | zero => simp [repWord_zero, proj_nil]
  | succ n ih => simp [repWord_succ, proj_append, hu, ih]

private lemma proj_pair_letterInv (X : Set G) (a : X × Bool) :
    proj X [a, letterInv a] = 1 := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [proj, letterVal, letterInv]

private lemma proj_replicate_single (X : Set G) (m : ℕ) (a : X × Bool) :
    proj X (List.replicate m a) = (letterVal a) ^ m := by
  simp [proj, List.map_replicate, List.prod_replicate]

private lemma mem_preimage_insert_repWord {X S : Set G} {u : List (X × Bool)}
    (hu : proj X u = 1) (n : ℕ) (w y : List (X × Bool)) :
    w ++ y ∈ preimage X S ↔ w ++ repWord n u ++ y ∈ preimage X S := by
  change proj X (w ++ y) ∈ S ↔ proj X (w ++ repWord n u ++ y) ∈ S
  simp [proj_append, proj_repWord X n u hu]

/-! ### Stack-behavior lemmas for visibly pushdown automata -/

private lemma run_no_ret_append_stack {α σ Γ : Type*} (M : VPA α σ Γ)
    {v : List α} (hv : ∀ b ∈ v, M.kind b ≠ .ret)
    (q₁ q₂ : σ) (s₀ s₁ s₂ : List Γ) :
    M.Run (q₁, s₀ ++ s₁) v (q₂, s₂) ↔
      ∃ s_top, s₂ = s_top ++ s₁ ∧ M.Run (q₁, s₀) v (q₂, s_top) := by
  induction v generalizing q₁ s₀ with
  | nil =>
    simp only [VPA.run_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨s₀, rfl, rfl, rfl⟩
    · rintro ⟨s_top, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons a v ih =>
    have ha : M.kind a ≠ .ret := hv a (List.mem_cons_self ..)
    have hv' : ∀ b ∈ v, M.kind b ≠ .ret := fun b hb => hv b (List.mem_cons_of_mem a hb)
    simp only [VPA.run_cons]
    cases hk : M.kind a with
    | ret => exact (ha hk).elim
    | call =>
      constructor
      · rintro ⟨⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨γ, hcall, rfl⟩
        rw [← List.cons_append] at hrun
        obtain ⟨s_top, rfl, hrun'⟩ := (ih hv' q' (γ :: s₀)).mp hrun
        refine ⟨s_top, rfl, (q', γ :: s₀), ?_, hrun'⟩
        simp only [VPA.Step, hk]
        exact ⟨γ, hcall, rfl⟩
      · rintro ⟨s_top, rfl, ⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨γ, hcall, rfl⟩
        refine ⟨(q', γ :: (s₀ ++ s₁)), ?_, ?_⟩
        · simp only [VPA.Step, hk]
          exact ⟨γ, hcall, rfl⟩
        · rw [← List.cons_append]
          exact (ih hv' q' (γ :: s₀)).mpr ⟨s_top, rfl, hrun⟩
    | int =>
      constructor
      · rintro ⟨⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨hint, rfl⟩
        obtain ⟨s_top, rfl, hrun'⟩ := (ih hv' q' s₀).mp hrun
        refine ⟨s_top, rfl, (q', s₀), ?_, hrun'⟩
        simp [VPA.Step, hk, hint]
      · rintro ⟨s_top, rfl, ⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨hint, ht'⟩
        subst t'
        refine ⟨(q', s₀ ++ s₁), ?_, ?_⟩
        · simp [VPA.Step, hk, hint]
        · exact (ih hv' q' s₀).mpr ⟨s_top, rfl, hrun⟩

private lemma run_no_ret_length_le {α σ Γ : Type*} (M : VPA α σ Γ)
    {v : List α} (hv : ∀ b ∈ v, M.kind b ≠ .ret)
    {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) v (q₂, s₂)) :
    s₁.length ≤ s₂.length := by
  induction v generalizing q₁ s₁ with
  | nil =>
    simp only [VPA.run_nil, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    exact le_rfl
  | cons a v ih =>
    have ha : M.kind a ≠ .ret := hv a (List.mem_cons_self ..)
    have hv' : ∀ b ∈ v, M.kind b ≠ .ret := fun b hb => hv b (List.mem_cons_of_mem a hb)
    rcases hrun with ⟨⟨q', s'⟩, hstep, hrun'⟩
    have hle := ih hv' hrun'
    cases hk : M.kind a with
    | ret => exact (ha hk).elim
    | call =>
      simp only [VPA.Step, hk] at hstep
      rcases hstep with ⟨γ, _, rfl⟩
      simp only [List.length_cons] at hle
      omega
    | int =>
      simp only [VPA.Step, hk] at hstep
      rcases hstep with ⟨_, rfl⟩
      exact hle

private lemma run_no_ret_has_call_length_ge {α σ Γ : Type*} (M : VPA α σ Γ)
    {v : List α} (hv : ∀ b ∈ v, M.kind b ≠ .ret) (hcall : ∃ b ∈ v, M.kind b = .call)
    {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) v (q₂, s₂)) :
    s₁.length + 1 ≤ s₂.length := by
  induction v generalizing q₁ s₁ with
  | nil =>
    rcases hcall with ⟨_, hb, _⟩
    cases hb
  | cons a v ih =>
    have ha : M.kind a ≠ .ret := hv a (List.mem_cons_self ..)
    have hv' : ∀ b ∈ v, M.kind b ≠ .ret := fun b hb => hv b (List.mem_cons_of_mem a hb)
    rcases hrun with ⟨⟨q', s'⟩, hstep, hrun'⟩
    cases hk : M.kind a with
    | ret => exact (ha hk).elim
    | call =>
      simp only [VPA.Step, hk] at hstep
      rcases hstep with ⟨γ, _, rfl⟩
      have hle := run_no_ret_length_le M hv' hrun'
      simp only [List.length_cons] at hle
      exact hle
    | int =>
      simp only [VPA.Step, hk] at hstep
      rcases hstep with ⟨_, rfl⟩
      have hcall' : ∃ b ∈ v, M.kind b = .call := by
        rcases hcall with ⟨b, hb, hkb⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · rw [hk] at hkb
          cases hkb
        · exact ⟨b, hb', hkb⟩
      exact ih hv' hcall' hrun'

private lemma run_repWord_no_ret_has_call_length {α σ Γ : Type*} (M : VPA α σ Γ)
    {u : List α} (hu : ∀ b ∈ u, M.kind b ≠ .ret) (hcall : ∃ b ∈ u, M.kind b = .call)
    (n : ℕ) {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) (repWord n u) (q₂, s₂)) :
    s₁.length + n ≤ s₂.length := by
  induction n generalizing q₁ s₁ with
  | zero =>
    simp only [repWord_zero, VPA.run_nil, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    omega
  | succ n ih =>
    rw [repWord_succ, VPA.run_append] at hrun
    rcases hrun with ⟨⟨q', s'⟩, h1, h2⟩
    have hstep := run_no_ret_has_call_length_ge M hu hcall h1
    have htail := ih h2
    omega

private lemma run_append_stack_of_le {α σ Γ : Type*} (M : VPA α σ Γ)
    (y : List α) (q₂ q₃ : σ) (s_top s₁ s' : List Γ) (hlen : y.length ≤ s_top.length) :
    M.Run (q₂, s_top ++ s₁) y (q₃, s') ↔
      ∃ s_rem, s' = s_rem ++ s₁ ∧ M.Run (q₂, s_top) y (q₃, s_rem) := by
  induction y generalizing q₂ s_top with
  | nil =>
    simp only [VPA.run_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨s_top, rfl, rfl, rfl⟩
    · rintro ⟨s_rem, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons a y ih =>
    simp only [List.length_cons] at hlen
    simp only [VPA.run_cons]
    cases hk : M.kind a with
    | call =>
      constructor
      · rintro ⟨⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨γ, hcall, rfl⟩
        rw [← List.cons_append] at hrun
        obtain ⟨s_rem, rfl, hrun'⟩ := (ih q' (γ :: s_top) (by simp; omega)).mp hrun
        refine ⟨s_rem, rfl, (q', γ :: s_top), ?_, hrun'⟩
        simp only [VPA.Step, hk]
        exact ⟨γ, hcall, rfl⟩
      · rintro ⟨s_rem, rfl, ⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨γ, hcall, rfl⟩
        refine ⟨(q', γ :: (s_top ++ s₁)), ?_, ?_⟩
        · simp only [VPA.Step, hk]
          exact ⟨γ, hcall, rfl⟩
        · rw [← List.cons_append]
          exact (ih q' (γ :: s_top) (by simp; omega)).mpr ⟨s_rem, rfl, hrun⟩
    | int =>
      constructor
      · rintro ⟨⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨hint, rfl⟩
        obtain ⟨s_rem, rfl, hrun'⟩ := (ih q' s_top (by omega)).mp hrun
        refine ⟨s_rem, rfl, (q', s_top), ?_, hrun'⟩
        simp [VPA.Step, hk, hint]
      · rintro ⟨s_rem, rfl, ⟨q', t'⟩, hstep, hrun⟩
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨hint, ht'⟩
        subst t'
        refine ⟨(q', s_top ++ s₁), ?_, ?_⟩
        · simp [VPA.Step, hk, hint]
        · exact (ih q' s_top (by omega)).mpr ⟨s_rem, rfl, hrun⟩
    | ret =>
      cases s_top with
      | nil => simp at hlen
      | cons γ s_top' =>
        simp only [List.length_cons] at hlen
        constructor
        · rintro ⟨⟨q', t'⟩, hstep, hrun⟩
          simp only [List.cons_append, VPA.Step, hk] at hstep
          rcases hstep with ⟨hret, rfl⟩
          obtain ⟨s_rem, rfl, hrun'⟩ := (ih q' s_top' (by omega)).mp hrun
          refine ⟨s_rem, rfl, (q', s_top'), ?_, hrun'⟩
          simp [VPA.Step, hk, hret]
        · rintro ⟨s_rem, rfl, ⟨q', t'⟩, hstep, hrun⟩
          simp only [VPA.Step, hk] at hstep
          rcases hstep with ⟨hret, ht'⟩
          subst t'
          refine ⟨(q', s_top' ++ s₁), ?_, ?_⟩
          · simp [List.cons_append, VPA.Step, hk, hret]
          · exact (ih q' s_top' (by omega)).mpr ⟨s_rem, rfl, hrun⟩

private lemma run_stack_length_le {α σ Γ : Type*} (M : VPA α σ Γ)
    {w : List α} {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) w (q₂, s₂)) :
    s₂.length ≤ s₁.length + w.length := by
  induction w generalizing q₁ s₁ with
  | nil =>
    simp only [VPA.run_nil, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    simp
  | cons a w ih =>
    rcases hrun with ⟨⟨q', s'⟩, hstep, hrun'⟩
    have htail := ih hrun'
    have hstep_le : s'.length ≤ s₁.length + 1 := by
      cases hk : M.kind a with
      | call =>
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨γ, _, rfl⟩
        simp
      | int =>
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨_, rfl⟩
        omega
      | ret =>
        cases s₁ with
        | nil =>
          simp only [VPA.Step, hk] at hstep
          rcases hstep with ⟨_, rfl⟩
          simp
        | cons γ s₁' =>
          simp only [VPA.Step, hk] at hstep
          rcases hstep with ⟨_, rfl⟩
          simp only [List.length_cons]
          omega
    simp only [List.length_cons]
    omega

private lemma run_no_call_length_le {α σ Γ : Type*} (M : VPA α σ Γ)
    {v : List α} (hv : ∀ b ∈ v, M.kind b ≠ .call)
    {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) v (q₂, s₂)) :
    s₂.length ≤ s₁.length := by
  induction v generalizing q₁ s₁ with
  | nil =>
    simp only [VPA.run_nil, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    exact le_rfl
  | cons a v ih =>
    have ha : M.kind a ≠ .call := hv a (List.mem_cons_self ..)
    have hv' : ∀ b ∈ v, M.kind b ≠ .call := fun b hb => hv b (List.mem_cons_of_mem a hb)
    rcases hrun with ⟨⟨q', s'⟩, hstep, hrun'⟩
    have htail := ih hv' hrun'
    cases hk : M.kind a with
    | call => exact (ha hk).elim
    | int =>
      simp only [VPA.Step, hk] at hstep
      rcases hstep with ⟨_, rfl⟩
      exact htail
    | ret =>
      cases s₁ with
      | nil =>
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨_, rfl⟩
        exact htail
      | cons γ s₁' =>
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨_, rfl⟩
        simp only [List.length_cons]
        omega

private lemma run_no_call_has_ret_length_le {α σ Γ : Type*} (M : VPA α σ Γ)
    {v : List α} (hv : ∀ b ∈ v, M.kind b ≠ .call) (hret : ∃ b ∈ v, M.kind b = .ret)
    {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) v (q₂, s₂)) :
    s₂.length ≤ s₁.length - 1 := by
  induction v generalizing q₁ s₁ with
  | nil =>
    rcases hret with ⟨_, hb, _⟩
    cases hb
  | cons a v ih =>
    have ha : M.kind a ≠ .call := hv a (List.mem_cons_self ..)
    have hv' : ∀ b ∈ v, M.kind b ≠ .call := fun b hb => hv b (List.mem_cons_of_mem a hb)
    rcases hrun with ⟨⟨q', s'⟩, hstep, hrun'⟩
    cases hk : M.kind a with
    | call => exact (ha hk).elim
    | ret =>
      have htail := run_no_call_length_le M hv' hrun'
      cases s₁ with
      | nil =>
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨_, rfl⟩
        simpa using htail
      | cons γ s₁' =>
        simp only [VPA.Step, hk] at hstep
        rcases hstep with ⟨_, rfl⟩
        simpa using htail
    | int =>
      simp only [VPA.Step, hk] at hstep
      rcases hstep with ⟨_, rfl⟩
      have hret' : ∃ b ∈ v, M.kind b = .ret := by
        rcases hret with ⟨b, hb, hkb⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · rw [hk] at hkb
          cases hkb
        · exact ⟨b, hb', hkb⟩
      exact ih hv' hret' hrun'

private lemma run_repWord_no_call_has_ret_length {α σ Γ : Type*} (M : VPA α σ Γ)
    {u : List α} (hu : ∀ b ∈ u, M.kind b ≠ .call) (hret : ∃ b ∈ u, M.kind b = .ret)
    (n : ℕ) {q₁ q₂ : σ} {s₁ s₂ : List Γ} (hrun : M.Run (q₁, s₁) (repWord n u) (q₂, s₂)) :
    s₂.length ≤ s₁.length - n := by
  induction n generalizing q₁ s₁ with
  | zero =>
    simp only [repWord_zero, VPA.run_nil, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    omega
  | succ n ih =>
    rw [repWord_succ, VPA.run_append] at hrun
    rcases hrun with ⟨⟨q', s'⟩, h1, h2⟩
    have hstep := run_no_call_has_ret_length_le M hu hret h1
    have htail := ih h2
    omega

/-! ### Regularity from positive-stack or negative-stack neutral words -/

private lemma isRegular_of_positive_neutral {X S : Set G}
    {σ Γ : Type} [Fintype σ] (M : VPA (X × Bool) σ Γ) (hMacc : M.accepts = preimage X S)
    (u : List (X × Bool)) (hu_proj : proj X u = 1)
    (hu_no_ret : ∀ b ∈ u, M.kind b ≠ .ret) (hu_has_call : ∃ b ∈ u, M.kind b = .call) :
    (preimage X S).IsRegular := by
  let Reach : List (X × Bool) → Set σ :=
    fun w => {q₁ | ∃ q₀ ∈ M.start, ∃ s₁, M.Run (q₀, []) w (q₁, s₁)}
  let F : Set σ → Language (X × Bool) :=
    fun Q => {y | ∃ q₁ ∈ Q, ∃ q₂ s_top,
      M.Run (q₁, []) (repWord y.length u) (q₂, s_top) ∧
        ∃ d, M.Run (q₂, s_top) y d ∧ d.1 ∈ M.accept}
  have hquot : (preimage X S).leftQuotient = F ∘ Reach := by
    funext w
    ext y
    rw [Language.mem_leftQuotient, mem_preimage_insert_repWord hu_proj y.length w y, ← hMacc,
      VPA.mem_accepts]
    have hrep_no_ret : ∀ b ∈ repWord y.length u, M.kind b ≠ .ret :=
      fun b hb => hu_no_ret b (mem_of_mem_repWord hb)
    constructor
    · rintro ⟨q₀, hq₀, ⟨q₃, s'⟩, hrun, hacc⟩
      rw [VPA.run_append] at hrun
      rcases hrun with ⟨⟨q₂, s₂⟩, hrun12, hrun3⟩
      rw [VPA.run_append] at hrun12
      rcases hrun12 with ⟨⟨q₁, s₁⟩, hrun1, hrun2⟩
      have hrun2' : M.Run (q₁, [] ++ s₁) (repWord y.length u) (q₂, s₂) := hrun2
      obtain ⟨s_top, rfl, htop⟩ :=
        (run_no_ret_append_stack M hrep_no_ret q₁ q₂ [] s₁ s₂).mp hrun2'
      have hlen : y.length ≤ s_top.length := by
        simpa using run_repWord_no_ret_has_call_length M hu_no_ret hu_has_call y.length htop
      obtain ⟨s_rem, _, hy⟩ := (run_append_stack_of_le M y q₂ q₃ s_top s₁ s' hlen).mp hrun3
      exact ⟨q₁, ⟨q₀, hq₀, s₁, hrun1⟩, q₂, s_top, htop, (q₃, s_rem), hy, hacc⟩
    · rintro ⟨q₁, ⟨q₀, hq₀, s₁, hrun1⟩, q₂, s_top, htop, ⟨q₃, s_rem⟩, hy, hacc⟩
      have hrun2 : M.Run (q₁, s₁) (repWord y.length u) (q₂, s_top ++ s₁) :=
        (run_no_ret_append_stack M hrep_no_ret q₁ q₂ [] s₁ (s_top ++ s₁)).mpr ⟨s_top, rfl, htop⟩
      have hlen : y.length ≤ s_top.length := by
        simpa using run_repWord_no_ret_has_call_length M hu_no_ret hu_has_call y.length htop
      have hrun3 : M.Run (q₂, s_top ++ s₁) y (q₃, s_rem ++ s₁) :=
        (run_append_stack_of_le M y q₂ q₃ s_top s₁ (s_rem ++ s₁) hlen).mpr ⟨s_rem, rfl, hy⟩
      refine ⟨q₀, hq₀, (q₃, s_rem ++ s₁), ?_, hacc⟩
      rw [VPA.run_append]
      exact ⟨(q₂, s_top ++ s₁), M.run_append.mpr ⟨(q₁, s₁), hrun1, hrun2⟩, hrun3⟩
  apply Language.IsRegular.of_finite_range_leftQuotient
  rw [hquot]
  exact (Set.finite_range F).subset (Set.range_comp_subset_range Reach F)

private lemma isRegular_of_negative_neutral {X S : Set G}
    {σ Γ : Type} [Fintype σ] (M : VPA (X × Bool) σ Γ) (hMacc : M.accepts = preimage X S)
    (u : List (X × Bool)) (hu_proj : proj X u = 1)
    (hu_no_call : ∀ b ∈ u, M.kind b ≠ .call) (hu_has_ret : ∃ b ∈ u, M.kind b = .ret) :
    (preimage X S).IsRegular := by
  let EmptyReach : List (X × Bool) → Set σ :=
    fun w => {q₂ | ∃ q₀ ∈ M.start, M.Run (q₀, []) (w ++ repWord w.length u) (q₂, [])}
  let F : Set σ → Language (X × Bool) :=
    fun Q => {y | ∃ q₂ ∈ Q, ∃ d, M.Run (q₂, []) y d ∧ d.1 ∈ M.accept}
  have hquot : (preimage X S).leftQuotient = F ∘ EmptyReach := by
    funext w
    ext y
    rw [Language.mem_leftQuotient, mem_preimage_insert_repWord hu_proj w.length w y, ← hMacc,
      VPA.mem_accepts]
    constructor
    · rintro ⟨q₀, hq₀, d, hrun, hacc⟩
      rw [VPA.run_append] at hrun
      rcases hrun with ⟨⟨q₂, s₂⟩, hrun12, hrun3⟩
      have hs₂ : s₂ = [] := by
        rw [VPA.run_append] at hrun12
        rcases hrun12 with ⟨⟨q₁, s₁⟩, hrun1, hrun2⟩
        have hlen1 : s₁.length ≤ w.length := by
          simpa using run_stack_length_le M hrun1
        have hlen2 : s₂.length ≤ s₁.length - w.length :=
          run_repWord_no_call_has_ret_length M hu_no_call hu_has_ret w.length hrun2
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hs₂
      exact ⟨q₂, ⟨q₀, hq₀, hrun12⟩, d, hrun3, hacc⟩
    · rintro ⟨q₂, ⟨q₀, hq₀, hrun12⟩, d, hrun3, hacc⟩
      exact ⟨q₀, hq₀, d, M.run_append.mpr ⟨(q₂, []), hrun12, hrun3⟩, hacc⟩
  apply Language.IsRegular.of_finite_range_leftQuotient
  rw [hquot]
  exact (Set.finite_range F).subset (Set.range_comp_subset_range EmptyReach F)

/--
**Theorem 2 (Ciobanu-Turaev, 2026).** Let $G$ be a group with a finite generating set $X$, and
fix a split of $\Sigma$ into call, internal and return letters that is not symmetric. If
$\pi^{-1}(S)$ is a visibly pushdown language over this split, then $S$ is recognisable.
-/
theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) (hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular := by
  have _ := hX
  have _ := hgen
  obtain ⟨σ, Γ, hσ, _, M, rfl, hMacc⟩ := h
  unfold IsSymmetric at hkind
  push Not at hkind
  by_cases h1 : ∃ a, M.kind a = .call ∧ IsOfFinOrder (letterVal a)
  · rcases h1 with ⟨a, hka, hfin⟩
    obtain ⟨m, hm_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine isRegular_of_positive_neutral M hMacc (List.replicate m a) ?_ ?_ ?_
    · rw [proj_replicate_single, hpow]
    · intro b hb
      rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
      rw [hka]
      decide
    · exact ⟨a, List.mem_replicate.mpr ⟨Nat.ne_of_gt hm_pos, rfl⟩, hka⟩
  · by_cases h2 : ∃ a, M.kind a = .call ∧ M.kind (letterInv a) ≠ .ret
    · rcases h2 with ⟨a, hka, hkinv⟩
      refine isRegular_of_positive_neutral M hMacc [a, letterInv a] (proj_pair_letterInv X a) ?_ ?_
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [hka]; decide
        · exact hkinv
      · exact ⟨a, by simp, hka⟩
    · have h3 : ∃ a, M.kind a = .ret ∧ M.kind (letterInv a) ≠ .call := by
        apply hkind
        · intro a hka hfin
          exact h1 ⟨a, hka, hfin⟩
        · intro a hka
          by_contra hne
          exact h2 ⟨a, hka, hne⟩
      rcases h3 with ⟨a, hka, hkinv⟩
      refine isRegular_of_negative_neutral M hMacc [a, letterInv a] (proj_pair_letterInv X a) ?_ ?_
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [hka]; decide
        · exact hkinv
      · exact ⟨a, by simp, hka⟩

end VPLGroups
