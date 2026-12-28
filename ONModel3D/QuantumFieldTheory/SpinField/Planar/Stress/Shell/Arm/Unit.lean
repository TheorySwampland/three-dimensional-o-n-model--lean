module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Magnetic

/-!
# The critical arm in the magnetic unit

The normalization is used at exactly the reciprocal mesh. The argument
requires only convergence of the given magnetic field and a bound for
the aligned boundary cost.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Critical.Interaction hiding radius
open Construction QFTInfra.Field.CorrelationFunction
open Scaling.Thermal.Dose (arm)
open Construction.WallGate (Cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem unit_rms (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ+ in atTop,
      (z (inverseWidth R)).val * Real.sqrt (boxSum ν R.val / (R.val : ℝ)^3) ≤ C := by
  let a (k : ℕ) := inverseWidth ⟨max k 1, zero_lt_one.trans_le (le_max_right ..)⟩
  have he : ∀ᶠ k : ℕ in atTop, (a k).val = (k : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    change ((max k 1 : ℕ) : ℝ)⁻¹ = _
    rw [max_eq_left hk]
  have ha : Vanishing a :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
      (he.mono fun _ hk => hk.symm)
  have hp : Tendsto (fun k : ℕ => (a k).val * (k : ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he, eventually_gt_atTop 0] with k hk hk'
    rw [hk, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk'.ne')]
  obtain ⟨C, hC, hc⟩ := magnetic_box_rms hν hS h (p := id) ha one_pos hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually hc] with R hR
  have hm : a R.val = inverseWidth R := by
    apply Subtype.ext
    change ((max R.val 1 : ℕ) : ℝ)⁻¹ = (R.val : ℝ)⁻¹
    rw [max_eq_left (show 1 ≤ R.val from R.pos)]
  simpa only [id, hm] using hR

theorem unit_arm (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ+ in atTop,
      (z (inverseWidth R)).val * arm betaChi (box (R.val - 1)) 0 ≤ D := by
  obtain ⟨A, hA, ha⟩ := unit_rms hν hS h
  refine ⟨32 * C * A, by positivity, ?_⟩
  filter_upwards [ha, tendsto_PNat_val_atTop_atTop.eventually (Arm.bound hν hC hc)]
    with R hR hr
  refine (mul_le_mul_of_nonneg_left hr (z (inverseWidth R)).property.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hR (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
