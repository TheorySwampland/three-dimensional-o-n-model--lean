module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Network
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The number of compatible signs falls by one factor of two at a genuine merge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} {g : Network V E} {w : E → Bool} {x y z : V}

def flip (g : Network V E) (w : E → Bool) (x : V) (τ : V → Bool) (y : V) : Bool :=
  if g.Linked w x y then !τ y else τ y

theorem flip_twice (g : Network V E) (w : E → Bool) (x : V) :
    Function.Involutive (g.flip w x) := by
  intro τ
  funext y
  by_cases h : g.Linked w x y <;> simp [flip, h]

theorem Aligned.flip {τ : V → Bool} (h : g.Aligned w τ) (x : V) :
    g.Aligned w (g.flip w x τ) := by
  intro e he
  simp only [Network.flip, (Linked.edge _ he).right_congr x, h e he]

theorem aligned_flip {τ : V → Bool} :
    g.Aligned w (g.flip w x τ) ↔ g.Aligned w τ := by
  refine ⟨fun h => ?_, fun h => h.flip x⟩
  have hh := h.flip x
  rw [g.flip_twice w x τ] at hh
  exact hh

variable [Fintype V]

def multiplicity (g : Network V E) (w : E → Bool) : ℝ :=
  ∑ τ : V → Bool, if g.Aligned w τ then (1 : ℝ) else 0

theorem multiplicity_nonneg (g : Network V E) (w : E → Bool) : 0 ≤ g.multiplicity w :=
  Finset.sum_nonneg fun _ _ => by split <;> first | exact zero_le_one | exact le_rfl

variable [DecidableEq E] {e : E}

theorem mult_redundant (h : g.Linked w (g.left e) (g.right e)) :
    g.multiplicity (Function.update w e true) = g.multiplicity w := by
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [insert_aligned, and_iff_left_of_imp (h τ)]

theorem mult_merge (h : ¬ g.Linked w (g.left e) (g.right e)) :
    2 * g.multiplicity (Function.update w e true) = g.multiplicity w := by
  let F := fun τ => if g.Aligned (Function.update w e true) τ then (1 : ℝ) else 0
  let φ : (V → Bool) ≃ (V → Bool) := (g.flip_twice w (g.left e)).toPerm
  rw [two_mul]
  change (∑ τ, F τ) + (∑ τ, F τ) = _
  conv_lhs => lhs; rw [← Equiv.sum_comp φ F]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change F (g.flip w (g.left e) τ) + F τ = _
  simp only [F, insert_aligned, aligned_flip, Network.flip, Linked.refl, ↓reduceIte,
    ite_eq_right h]
  by_cases ht : g.Aligned w τ <;> simp only [ht, true_and, false_and]
  · cases τ (g.left e) <;> cases τ (g.right e) <;> simp
  · simp

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
