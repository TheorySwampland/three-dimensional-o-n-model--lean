module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Contact

/-! A stationary law can be recognized at one instant. The trace factor
in the two-point discrepancy is independent of time, and its derivative
vanishes on the normalizing probe by the definition of the rate. Hence it
vanishes to first order on all probes, including every dilated probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open FirstZero.Ball (RealWord)
open Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem hasDerivAt_discrepancy (Δ : ℝ) (q : RealTest) :
    HasDerivAt (fun t => discrepancy μ Δ q (spacing t))
      (2 * (rate μ q + Δ * variance μ q)) 0 := by
  have h0 : Dilation.probe (spacing 0) q = q := by
    apply SchwartzMap.ext
    intro x
    change q (Real.exp (-(0 : ℝ)) • x) = _
    rw [neg_zero, Real.exp_zero, one_smul]
  have hv : HasDerivAt (fun t => variance μ (Dilation.probe (spacing t) q))
      (2 * rate μ q + 2 * 3 * variance μ q) 0 := by
    have h := hasDerivAt_pull_word hν hS hp hμ (fun _ => 0) (fun _ : Fin 2 => q) 0
    simp only [Function.comp_def, h0, variation_pair, Nat.cast_ofNat] at h
    exact h
  have hd : HasDerivAt (fun t => (spacing t).val ^ (Δ - 3)) (-(Δ - 3)) 0 := by
    simp_rw [Real.rpow_def_of_pos (spacing _).property]
    simpa only [spacing, Real.log_exp, Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero,
      neg_one_mul, one_mul] using! (((hasDerivAt_id' (0 : ℝ)).neg.mul_const (Δ - 3)).exp)
  refine (hv.fun_sub ((hd.fun_pow 2).mul_const (variance μ q))).congr_deriv ?_
  norm_num [spacing]
  ring

/-- No assumption on the two-point contact is needed. -/
theorem rate_of_response_zero (hz : ∀ i, response i p μ = 0) (q : RealTest) :
    rate μ q = rate μ p * variance μ q := by
  let Δ := -rate μ p
  have he : (fun t => (∫ x, p x ^ 2) * discrepancy μ Δ q (spacing t)) =
      fun t => (∫ x, q x ^ 2) * discrepancy μ Δ p (spacing t) :=
    funext fun t => discrepancy_trace hν hS hp hμ
      (homogeneous_of_response_zero hν hS hp hμ hz) q (spacing t)
  have hd := (hasDerivAt_discrepancy hν hS hp hμ Δ q).const_mul (∫ x, p x ^ 2)
  rw [he] at hd
  have H := hd.unique ((hasDerivAt_discrepancy hν hS hp hμ Δ p).const_mul (∫ x, q x ^ 2))
  have hv : variance μ p = 1 := by
    simpa only [variance, RealWord, mixedMoment, Fin.prod_const] using!
      (cluster_unit hν hS hp hμ).2
  simp only [hv, Δ, mul_one, add_neg_cancel, mul_zero, neg_mul, ← sub_eq_add_neg] at H
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left
    (probe_square_ne_zero hp))).resolve_left two_ne_zero)

/-- A single cluster law is fixed as soon as every separated reading has
zero infinitesimal response there. No other point on the orbit is tested. -/
theorem scales_of_response_zero (hz : ∀ i, response i p μ = 0) :
    Scales μ (-rate μ p) := by
  refine (scales_iff_instantaneous hν hS hp hμ).mpr ⟨fun i => ?_, fun r => ?_⟩
  · rw [neg_mul_neg]
    exact sub_eq_zero.mp (hz i)
  · rw [neg_neg]
    exact rate_of_response_zero hν hS hp hμ hz _

theorem scales_iff_response_zero :
    (∃ Δ : ℝ, Scales μ Δ) ↔ ∀ i, response i p μ = 0 :=
  ⟨fun ⟨_, hd⟩ => response_zero hν hS hp hμ hd,
    fun hz => ⟨_, scales_of_response_zero hν hS hp hμ hz⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
