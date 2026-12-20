module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.SmallField
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.SymmetricField
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp

/-! The three small fields in continuity/sphere.md, lines 39–46.
The variance term cancels the second moment in the first field and
leaves the quadratic penalty on the mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def logTilt (μ : Measure Ω) (G : Ω → ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (G x) ∂μ)

def expanded (μ : Measure Ω) (F Y : Ω → ℝ) (b C ε : ℝ) : ℝ :=
  2 * C * b * (∫ x, Y x ∂μ) + logTilt μ (fun x => ε * (F x - C * (Y x)^2)) / ε +
    (logTilt μ (fun x => Real.sqrt (2 * C * ε) * Y x) +
      logTilt μ (fun x => -Real.sqrt (2 * C * ε) * Y x)) / (2 * ε) - C * b^2

theorem abs_expanded_sub_le (μ : Measure Ω) [IsProbabilityMeasure μ] {F Y : Ω → ℝ}
    (hf : Measurable F) (hy : Measurable Y) {ε C M : ℝ}
    (hM : ∀ x, |F x - C * (Y x)^2| ≤ M) (hY : ∀ x, |Y x| ≤ 1)
    (hc : 0 < C) (he : 0 < ε) (hs : ε * M ≤ 1 / 4) (b : ℝ) :
    |expanded μ F Y b C ε - ((∫ x, F x ∂μ) - C * ((∫ x, Y x ∂μ) - b)^2)| ≤
      ε * M^2 + 2 * C * Real.sqrt (2 * C * ε) := by
  let G (x : Ω) := F x - C * (Y x)^2
  have hg : Measurable G := hf.sub (measurable_const.mul (hy.pow_const 2))
  have hi : Integrable G μ := Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hiY : Integrable (fun x => (Y x)^2) μ := by
    refine Integrable.of_bound (hy.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hY x)
  have hF : (∫ x, F x ∂μ) = (∫ x, G x ∂μ) + C * ∫ x, (Y x)^2 ∂μ := by
    rw [← integral_const_mul,← integral_add hi (hiY.const_mul C)]
    simp only [G,sub_add_cancel]
  let t := Real.sqrt (2 * C * ε)
  let L := logTilt μ (fun x => ε * G x) / ε
  let S := logTilt μ (fun x => t * Y x) + logTilt μ (fun x => -t * Y x)
  let V := (∫ x, (Y x)^2 ∂μ) - (∫ x, Y x ∂μ)^2
  have hL : |L - ∫ x, G x ∂μ| ≤ ε * M^2 :=
    abs_log_integral_exp_div_sub_le μ hg hM he hs
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hS : |S / t^2 - V| ≤ 2 * t := abs_symmetric_field_sub_variance_le μ hy hY ht
  have hscale : S / (2 * ε) = C * (S / t^2) := by
    rw [show t^2 = 2 * C * ε from Real.sq_sqrt (by positivity)]
    field_simp
  have herr : expanded μ F Y b C ε - ((∫ x, F x ∂μ) - C * ((∫ x, Y x ∂μ) - b)^2) =
      (L - ∫ x, G x ∂μ) + C * (S / t^2 - V) := by
    change 2 * C * b * (∫ x, Y x ∂μ) + L + S / (2 * ε) - C * b^2 - _ = _
    rw [hF,hscale]
    dsimp only [V]
    ring
  rw [herr]
  refine (abs_add_le _ _).trans (add_le_add hL ?_)
  rw [abs_mul,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hS hc.le).trans_eq (by dsimp only [t]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
