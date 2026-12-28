module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Mono

/-! Binary angle profiles give simultaneous monotonicity in the couplings and
the two fields, provided the two enlarged fields have disjoint supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open Susceptibility Ray Stiffness.Slab

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)

theorem cross_swap (J : E → ℝ) (a b : V → ℝ) :
    cross u v J a b = cross u v J b a := by
  unfold cross T
  rw [Finset.sum_comm, add_comm a b]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [kernel_comm y x, mul_comm (a y)]

theorem latticeCross_swap (D : Finset Site) (a b : ↥D → ℝ) :
    latticeCross D a b = latticeCross D b a :=
  cross_swap _ _ _ _ _

theorem form_cross (J : E → ℝ) (a b f : V → ℝ)
    (hf : ∀ x, (f x = 0 ∧ a x = 0) ∨ (f x = 1 ∧ b x = 0)) :
    form (T u v J (a + b)) (a + b) f = 2 * cross u v J a b := by
  rw [two_mul]
  conv_rhs => rhs; rw [cross_swap]
  unfold form cross
  rw [add_comm b a, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases hf x with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hf y with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
    simp [h1,h2,h3,h4]

theorem cross_mono {J J' : E → ℝ} {a b a' b' : V → ℝ} (hJ : 0 ≤ J) (hJ' : J ≤ J')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a ≤ a') (hle' : b ≤ b')
    (hdis : ∀ x, a' x * b' x = 0) :
    cross u v J a b ≤ cross u v J' a' b' := by
  classical
  let f (x : V) : ℝ := if a' x = 0 then 0 else 1
  have hf (x : V) : (f x = 0 ∧ a' x = 0) ∨ (f x = 1 ∧ b' x = 0) := by
    by_cases h : a' x = 0
    · exact .inl ⟨ite_eq_left h, h⟩
    · exact .inr ⟨ite_eq_right h, (mul_eq_zero.mp (hdis x)).resolve_left h⟩
  have hg (x : V) : (f x = 0 ∧ a x = 0) ∨ (f x = 1 ∧ b x = 0) := by
    rcases hf x with h | h
    · exact .inl ⟨h.1, le_antisymm ((hle x).trans_eq h.2) (ha x)⟩
    · exact .inr ⟨h.1, le_antisymm ((hle' x).trans_eq h.2) (hb x)⟩
  have h := Ray.mono (w := a + b) (w' := a' + b') u v hJ hJ'
    (add_nonneg ha hb) (add_le_add hle hle') f
  rw [form_cross u v J a b f hg, form_cross u v J' a' b' f hf] at h
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
