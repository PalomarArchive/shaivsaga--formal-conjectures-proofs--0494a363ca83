/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung.
Released under the Apache 2.0 license as described in the file LICENSE. See NOTICE for attribution.
-/
module

public import Mathlib

@[expose] public section

namespace NiemenmaaConjecture

universe u

structure IsLoop (Q : Type*) [Mul Q] [One Q] : Prop where
  one_mul : ∀ x : Q, 1 * x = x
  mul_one : ∀ x : Q, x * 1 = x
  leftMul_bijective : ∀ a : Q, Function.Bijective (a * ·)
  rightMul_bijective : ∀ a : Q, Function.Bijective (· * a)

noncomputable def loopMltGroup (Q : Type*) [Mul Q] [One Q] (hQ : IsLoop Q) :
    Subgroup (Equiv.Perm Q) :=
  Subgroup.closure
    ({Equiv.ofBijective (a * ·) (hQ.leftMul_bijective a) | a : Q} ∪
      {Equiv.ofBijective (· * a) (hQ.rightMul_bijective a) | a : Q})

noncomputable def loopInnGroup (Q : Type*) [Mul Q] [One Q] (hQ : IsLoop Q) :
    Subgroup (Equiv.Perm Q) :=
  loopMltGroup Q hQ ⊓ MulAction.stabilizer (Equiv.Perm Q) (1 : Q)

def loopCenter (Q : Type*) [Mul Q] [One Q] : Set Q :=
  {z : Q | (∀ x : Q, z * x = x * z) ∧
    ∀ x y : Q,
      z * (x * y) = (z * x) * y ∧
      x * (z * y) = (x * z) * y ∧
      x * (y * z) = (x * y) * z}

def IsCentrallyNilpotentLoopLe : ℕ → ∀ (Q : Type u) [Mul Q] [One Q], Prop
  | 0, Q, _, _ => IsLoop Q ∧ Subsingleton Q
  | c + 1, Q, _, _ =>
      IsLoop Q ∧ ∃ (Q' : Type u) (_ : Mul Q') (_ : One Q') (f : Q →ₙ* Q'),
        Function.Surjective f ∧
          (∀ x : Q, f x = 1 → x ∈ loopCenter Q) ∧
          @IsCentrallyNilpotentLoopLe c Q' _ _

end NiemenmaaConjecture

namespace NiemenmaaConjecture

theorem csorgo_abelian_inner_mapping_class_three :
    ∃ (Q : Type) (_ : Finite Q) (_ : Mul Q) (_ : One Q) (hQ : IsLoop Q),
      (∀ σ τ : loopInnGroup Q hQ, σ * τ = τ * σ) ∧
      IsCentrallyNilpotentLoopLe 3 Q ∧
      ¬ IsCentrallyNilpotentLoopLe 2 Q := by
  sorry

end NiemenmaaConjecture
