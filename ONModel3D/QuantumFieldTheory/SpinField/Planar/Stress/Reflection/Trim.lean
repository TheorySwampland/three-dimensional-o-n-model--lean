module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform geometric truncation

With two fixed pinning costs, a hole of relative radius `1/b` gives
an error of order `1/b`. A single large integer works at every
sufficiently large inner radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

namespace WallGate

theorem SmallHole.truncation (hh : SmallHole)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, 8 * t ≤ m →
      Cost betaChi (box m \ box (4 * t)) (box m \ box (8 * t)) (cubeWall (4 * t + 1)) A)
    {σ : ℝ} (hσ : σ < 1) : Truncation σ := by
  obtain ⟨D, _, hh⟩ := hh
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨A, hA, ha⟩ := ha
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨b, hb, hb', hh'⟩ :=
    ((eventually_ge_atTop 16).and ((ht.eventually_ge_atTop (C * A * D)).and hh)).exists
  have hp : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hu : C * A * (D / b) ≤ (b : ℝ) ^ (-σ) := by
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm _ (b : ℝ)]
    change C * A * D ≤ (b : ℝ) ^ (1 - σ) at hb'
    rwa [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one] at hb'
  refine ⟨b, hb, C * A, mul_pos hC hA, ?_⟩
  filter_upwards [hc, ha, hh', eventually_gt_atTop 0] with t hct hat hht hpt X hx hs
  have hr : 8 * t < b * t := Nat.mul_lt_mul_of_pos_right (by omega) hpt
  obtain ⟨Y, hy, hl, hm, he, hv⟩ := Trim.step hpt hr hC hA hct
    (hat _ (by omega)) hht hx hs
  refine ⟨Y, hy, hl, hm, he.trans (mul_le_mul_of_nonneg_right hu ?_), hv⟩
  rw [prediction_wall hx.1]
  exact integral_nonneg fun _ => abs_nonneg _

end WallGate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
