module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-! Conversion of single-end power estimates to the central annulus of a four-arm event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open WallGate

variable {t L : ℕ} {σ C K : ℝ}

/-- The inner and outer retained portions of the punctured window. -/
def first (t L : ℕ) : Finset Site := window t L ∩ box (2 * (64 * t))
def last (t L : ℕ) : Finset Site := window t L \ box (L / 2 - 1)

theorem disjoint_ends (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L) :
    Disjoint (first t L) (last t L) := by
  refine Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hy).2 ?_
  exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp (Finset.mem_inter.mp hx).2).trans
    (Nat.cast_le.mpr (by omega : 2 * (64 * t) ≤ L / 2 - 1)))

theorem strict_power (h : Thin.PowerOne σ C K) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L) (hfar : 1024 * K * t ≤ L) :
    Angle.UniformCross (window t L) (first t L) (last t L)
      ((C * (1024 : ℝ) ^ σ) * ((t : ℝ) / L) ^ σ) := by
  have h₁ : (L : ℝ) ≤ 8 * ((L / 4 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : L ≤ 8 * (L / 4))
  have h₂ : K * ((2 * (64 * t) : ℕ) : ℝ) ≤ ((L / 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h₃ : ∀ x ∈ first t L, ‖x - (0 : Site)‖ ≤ ((2 * (64 * t) : ℕ) : ℝ) :=
    fun _ hx => by rw [sub_zero]; exact Critical.mem_box_norm.mp (Finset.mem_inter.mp hx).2
  have h₄ : ∀ x ∈ last t L, ((L / 4 : ℕ) : ℝ) ≤ ‖x - (0 : Site)‖ := by
    intro x hx
    rw [sub_zero]
    have hn := (Finset.mem_sdiff.mp hx).2
    refine (Nat.cast_le.mpr (by omega : L / 4 ≤ L / 2 - 1)).trans ?_
    exact (lt_of_not_ge fun h' => hn (Critical.mem_box_norm.mpr h')).le
  refine (h _ _ (by omega) h₂ 0 _ _ _ h₃ h₄).mono ?_
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1024) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hσ) hC
  have hl : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hr : 0 < ((L / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L / 4)
  rw [← mul_div_assoc, div_le_div_iff₀ hr hl]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
