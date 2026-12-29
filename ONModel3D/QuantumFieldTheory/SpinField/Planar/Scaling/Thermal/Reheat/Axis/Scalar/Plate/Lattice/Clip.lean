module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Measure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fourth moment controls the reflected-square error of clipping a
real observable to a bounded interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open MeasureTheory StatisticalMechanics PhaseDiagram

local notation "Ω" => SpinConfiguration 2

def clip (M : ℝ) (V : Ω → ℝ) (σ : Ω) : ℝ :=
  max (-M) (min M (V σ))

theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (V : Ω → ℝ) (σ : Ω) :
    |clip M V σ| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hM).trans hM) (min_le_left _ _)⟩

theorem continuous_clip (M : ℝ) {V : Ω → ℝ} (hV : Continuous V) :
    Continuous (clip M V) :=
  continuous_const.max (continuous_const.min hV)

theorem negative.clip {V : Ω → ℝ} (hV : negative V) (M : ℝ) :
    negative (clip M V) := by
  obtain ⟨hc,T,hT,ht⟩ := hV
  exact ⟨continuous_clip M hc,T,hT,fun _ _ h => congrArg (fun v => max (-M) (min M v)) (ht h)⟩

private theorem clip_error {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (x - max (-M) (min M x))^2 ≤ x^4 / M^2 := by
  have htail (hx : M ≤ |x|) : x^2 ≤ x^4 / M^2 := by
    have h := pow_le_pow_left₀ hM.le hx 2
    rw [sq_abs] at h
    refine (le_div_iff₀ (sq_pos_of_pos hM)).mpr ((mul_le_mul_of_nonneg_left h (sq_nonneg x)).trans_eq ?_)
    ring
  by_cases hx : M < x
  · rw [min_eq_left hx.le,max_eq_right (by linarith only [hM])]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hx.le) (sub_le_self x hM.le) 2).trans (htail ?_)
    rw [abs_of_nonneg (hM.le.trans hx.le)]
    exact hx.le
  have hxm : x ≤ M := le_of_not_gt hx
  rw [min_eq_right hxm]
  by_cases hy : x < -M
  · rw [max_eq_left hy.le]
    calc
      _ = (-(x - (-M)))^2 := (neg_sq _).symm
      _ ≤ (-x)^2 := pow_le_pow_left₀ (by linarith only [hy]) (by linarith only [hM]) 2
      _ = x^2 := neg_sq _
      _ ≤ _ := htail (by rw [abs_of_nonpos (by linarith only [hy,hM])]; linarith only [hy])
  · rw [max_eq_right (le_of_not_gt hy),sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity

theorem square_sub_clip_le (b : Length.Band) {V : Ω → ℝ} {M C : ℝ}
    (hV : Continuous V) (hM : 0 < M)
    (hC : (∫ σ, (V σ)^4 ∂(XY.freeState b).toMeasure) ≤ C^4) :
    square b (V-clip M V) ≤ C^4 / M^2 := by
  let μ := (XY.freeState b).toMeasure
  have hc : Continuous (V-clip M V) := hV.sub (continuous_clip M hV)
  have h₁ : Integrable (fun σ => (V σ - clip M V σ)^2) μ :=
    (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun σ => (V σ)^4 / M^2) μ :=
    ((hV.pow 4).div_const (M^2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, (V σ - clip M V σ)^2 ∂μ := reflected_le_second b hc
    _ ≤ ∫ σ, (V σ)^4 / M^2 ∂μ := integral_mono h₁ h₂ fun σ => clip_error hM (V σ)
    _ = (∫ σ, (V σ)^4 ∂μ) / M^2 := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right hC (sq_nonneg M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
