module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Tests
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Response
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Ring

/-! The model norm excesses are admissible majorants on both compact
edges. A bounded posterior need not converge at the ends or at the
pole, because the square norm vanishes there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real Filter Set Polynomial
open scoped Topology ComplexConjugate

variable {F P : ℝ → ℝ} {s c : ℝ} {v : ℝ[X]}

theorem weighted_posterior (h : Density F) (hP : Band P) (s c : ℝ) :
    ContinuousOn (fun r => arcNorm F s c r * P (s + top c r)) (Icc (0 : ℝ) 1) := by
  intro r hr
  have ha := arc_norm_continuous h c s r hr
  by_cases hn : r ∈ Ioo (0 : ℝ) 1 ∧ r ≠ c
  · have hp := hn.1.1
    have hq := sub_pos.mpr hn.1.2
    have he := sub_ne_zero.mpr hn.2.symm
    apply ha.mul
    have hpc := hP.continuous
    simp only [top_split]
    fun_prop (disch := first | assumption | positivity)
  have he : r = 0 ∨ r = 1 ∨ r = c := by
    simp only [mem_Icc] at hr
    simp only [mem_Ioo] at hn
    grind
  have hz : arcNorm F s c r = 0 := by
    rcases he with rfl | rfl | rfl <;> simp [arcNorm, height]
  rw [ContinuousWithinAt, hz, zero_mul]
  rw [ContinuousWithinAt, hz] at ha
  obtain ⟨M, _, hm⟩ := hP.bound
  exact ha.zero_mul_isBoundedUnder_le ⟨M, eventually_map.mpr (Eventually.of_forall fun u =>
    (Real.norm_eq_abs _).trans_le (hm (s + top c u)))⟩

theorem upperExcess_continuous (h : Density F) (hP : Band P)
    (s c b : ℝ) (p q v : ℝ[X]) (M t : ℝ) :
    ContinuousOn (upperExcess F P s c b p q v M t) (Icc (0 : ℝ) 1) := by
  have ha := arc_norm_continuous h c s
  have hw := weighted_posterior h hP s c
  have hh : Continuous (arcPart b p q) :=
    Complex.continuous_re.comp ((model_diff 0 b p q).continuous.comp
      (Complex.continuous_conj.comp continuous_rim))
  have hv : Continuous (direction v) :=
    (Complex.continuous_im.comp (v.continuous_aeval.comp continuous_rim)).neg
  have hc := charge_continuous v
  have he : upperExcess F P s c b p q v M t = fun r =>
      exp (2 * arcPart b p q r) *
        (arcNorm F s c r * (1 + t^2 * M^2 * charge v r) +
          2 * t * (arcNorm F s c r * P (s + top c r)) * direction v r) - 1 := by
    funext r
    unfold upperExcess cross
    ring
  rw [he]
  fun_prop

theorem excess (h : Density F) (h₂ : ContDiff ℝ 2 F) (hP : Band P)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hv : v.coeff 0 = 0) (s b : ℝ) (p q : ℝ[X]) (M t : ℝ) :
    Half.Excess (lowerExcess F s c b p v M t) (upperExcess F P s c b p q v M t) := by
  refine ⟨?_, ?_, ?_, upperExcess_continuous h hP s c b p q v M t, ?_, ?_⟩
  · have h₁ : v.eval 0 = 0 := (coeff_zero_eq_eval_zero v).symm.trans hv
    simp [lowerExcess, basePart, h₁]
  · have h₁ := diameter_norm_continuous h hc s
    have hp := p.continuous
    have hv' := v.continuous
    unfold lowerExcess basePart
    fun_prop
  · have h₁ := diameter_norm_smooth h₂ hc s
    have hp := poly_smooth p
    have hv' := poly_smooth v
    unfold lowerExcess basePart
    fun_prop
  · norm_num [upperExcess, lowerExcess, arcNorm, diameterNorm, height]
  · norm_num [upperExcess, lowerExcess, arcNorm, diameterNorm, height]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
