module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Clip
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Interpolate
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.DualCut

/-! Higher moments give a uniform second-moment error for clipping
real readings before passing to the thermal transfer estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

open MeasureTheory
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine (clip_diff)
open Selection.Letter.Packet.Field.Plane.Vertex (norm_pow_integral)

local notation "Ω" => SpinConfiguration 2

private theorem point_error {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (x - max (-M) (min M x))^2 ≤ |x|^(2*p) / (M^(p-1))^2 := by
  have he : |x - max (-M) (min M x)| ≤ |x|^p / M^(p-1) := by
    rcases le_or_gt |x| M with h | h
    · obtain ⟨hl,hu⟩ := abs_le.mp h
      rw [min_eq_right hu,max_eq_right hl,sub_self,abs_zero]
      positivity
    have hc : |x - max (-M) (min M x)| ≤ |x| := by
      simpa only [min_comm x M] using clip_diff x M hM.le
    refine hc.trans ((le_div_iff₀ (pow_pos hM _)).mpr ?_)
    calc
      _ ≤ |x| * |x|^(p-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le h.le _) (abs_nonneg _)
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hp]
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rwa [sq_abs,div_pow,← pow_mul,Nat.mul_comm p 2] at h

theorem clip_error {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ}
    (hw : Continuous W) {p : ℕ} (hp : 1 ≤ p) {A M : ℝ} (hM : 0 < M)
    (hA : lpNorm W (2*p : ℕ) μ ≤ A) :
    lpNorm (W - Plate.Lattice.clip M W) 2 μ ≤ A ^ p / M ^ (p-1) := by
  let V := W - Plate.Lattice.clip M W
  have hc : Continuous V := hw.sub (Plate.Lattice.continuous_clip M hw)
  have hA₀ : 0 ≤ A := lpNorm_nonneg.trans hA
  have h₂ : lpNorm V 2 μ ^ 2 = ∫ σ, (V σ)^2 ∂μ := by
    simpa only [Nat.cast_ofNat,Real.norm_eq_abs,sq_abs] using
      norm_pow_integral hc.aestronglyMeasurable (p := 2) (by decide)
  have hpow : lpNorm W (2*p : ℕ) μ ^ (2*p) = ∫ σ, |W σ|^(2*p) ∂μ := by
    simpa only [Real.norm_eq_abs] using
      norm_pow_integral hw.aestronglyMeasurable (p := 2*p) (by omega)
  change lpNorm V 2 μ ≤ _
  refine (sq_le_sq₀ lpNorm_nonneg
    (div_nonneg (pow_nonneg hA₀ _) (pow_nonneg hM.le _))).mp ?_
  rw [h₂]
  calc
    _ ≤ ∫ σ, |W σ|^(2*p) / (M^(p-1))^2 ∂μ :=
      integral_mono ((hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hw.abs.pow (2*p)).div_const _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun σ => point_error hp hM (W σ))
    _ = lpNorm W (2*p : ℕ) μ ^ (2*p) / (M^(p-1))^2 := by rw [integral_div,← hpow]
    _ ≤ A^(2*p) / (M^(p-1))^2 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ lpNorm_nonneg hA _) (sq_nonneg _)
    _ = _ := by rw [div_pow,← pow_mul A,Nat.mul_comm p 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer
