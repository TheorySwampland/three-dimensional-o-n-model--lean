module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Growth
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Disk
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Strip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The increase of the partition function under a small imaginary angle is
controlled by the curvature at zero angle. The error is of fourth order in
the ratio of the angle to the width of the zero-free strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)

variable {I E K : Type} [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {κ : K → I} {g d : K → ℝ}


/-- The exponent of the turned legs as a continuous function. -/
def legMap (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ) (z : ℂ) :
    C(I → Spin N, ℂ) :=
  gaugeMap i j u v J κ g d 0 0 0 + ∑ k, (g k : ℂ) • ((Complex.cos (z * d k) - 1) • coordMap (κ k) i -
    Complex.sin (z * d k) • coordMap (κ k) j)

theorem legMap_apply (z : ℂ) (σ : I → Spin N) :
    legMap i j u v J κ g d z σ = legAction i j u v J κ g d z σ := by
  simp only [legMap, ContinuousMap.add_apply, gaugeMap_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, coordMap, ContinuousMap.coe_mk]
  rw [← legAction_eq_gauge, legAction, legAction, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [zero_mul, Complex.cos_zero, Complex.sin_zero]
  ring

/-- The first derivative of the exponent. -/
def legSlope (i j : Fin N) (κ : K → I) (g d : K → ℝ) (z : ℂ) : C(I → Spin N, ℂ) :=
  ∑ k, (g k : ℂ) • ((-Complex.sin (z * d k) * d k) • coordMap (κ k) i -
    (Complex.cos (z * d k) * d k) • coordMap (κ k) j)

theorem hasDerivAt_legMap (z : ℂ) :
    HasDerivAt (legMap (N := N) i j u v J κ g d) (legSlope i j κ g d z) z := by
  have h1 (k : K) : HasDerivAt (fun w : ℂ => w * d k) (d k) z := by
    simpa using (hasDerivAt_id z).mul_const (d k : ℂ)
  have h (k : K) : HasDerivAt (fun w : ℂ => (g k : ℂ) • ((Complex.cos (w * d k) - 1) •
      coordMap (N := N) (κ k) i - Complex.sin (w * d k) • coordMap (κ k) j))
        ((g k : ℂ) • ((-Complex.sin (z * d k) * d k) • coordMap (κ k) i -
          (Complex.cos (z * d k) * d k) • coordMap (κ k) j)) z :=
    ((((h1 k).ccos.sub_const 1).smul_const _).fun_sub ((h1 k).csin.smul_const _)).fun_const_smul _
  exact (HasDerivAt.fun_sum fun k _ => h k).const_add _

theorem hasDerivAt_legSlope :
    HasDerivAt (legSlope (N := N) i j κ g d)
      (∑ k, (g k : ℂ) • (-(d k : ℂ)^2 • coordMap (κ k) i)) 0 := by
  have h1 (k : K) : HasDerivAt (fun w : ℂ => w * d k) (d k) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).mul_const (d k : ℂ)
  have h (k : K) : HasDerivAt (fun w : ℂ => (g k : ℂ) • ((-Complex.sin (w * d k) * d k) •
      coordMap (N := N) (κ k) i - (Complex.cos (w * d k) * d k) • coordMap (κ k) j))
        ((g k : ℂ) • (-(d k : ℂ)^2 • coordMap (κ k) i)) 0 := by
    refine (((((h1 k).csin.fun_neg.mul_const _).smul_const _).fun_sub
      (((h1 k).ccos.mul_const _).smul_const _)).fun_const_smul _).congr_deriv ?_
    ext σ
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, zero_mul,
      Complex.cos_zero, Complex.sin_zero, neg_zero, one_mul]
    ring
  exact HasDerivAt.fun_sum fun k _ => h k

variable [Fintype I]

/-- The curvature of the partition function at zero angle. -/
def legCurvature (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ)
    (h : I → ℝ) : ℝ :=
  mean (act i u v J h) (fun σ => ∑ k, g k * (d k)^2 * (σ (κ k)).val i) -
    mean (act i u v J h) (fun σ => (∑ k, g k * d k * (σ (κ k)).val j)^2)

theorem second_legValue [DecidableEq I] :
    iteratedDeriv 2 (legValue (N := N) i j u v J κ g d) 0 =
      -((legCurvature (N := N) i j u v J κ g d (legTotal κ g) : ℝ) : ℂ) *
        legValue (N := N) i j u v J κ g d 0 := by
  have h0 : legValue (N := N) i j u v J κ g d =
      fun z => ∫ σ, Complex.exp (legMap i j u v J κ g d z σ) ∂prior I N := by
    funext z
    simp only [legMap_apply]
    rfl
  have h1 : deriv (legValue (N := N) i j u v J κ g d) = fun z =>
      ∫ σ, legSlope i j κ g d z σ * Complex.exp (legMap i j u v J κ g d z σ) ∂prior I N := by
    funext z
    rw [h0]
    exact (hasDerivAt_exponential (hasDerivAt_legMap z)).deriv
  have h2 := (hasDerivAt_weighted (μ := prior I N) (hasDerivAt_legSlope (N := N) (i := i) (j := j)
    (κ := κ) (g := g) (d := d)) (hasDerivAt_legMap (N := N) (i := i) (j := j)
      (u := u) (v := v) (J := J) (κ := κ) (g := g) (d := d) 0)).deriv
  let H := act (N := N) i u v J (legTotal κ g)
  let A (σ : I → Spin N) := ∑ k, g k * (d k)^2 * (σ (κ k)).val i
  let B (σ : I → Spin N) := (∑ k, g k * d k * (σ (κ k)).val j)^2
  have hx (x : I) (c : Fin N) : Continuous fun σ : I → Spin N => (σ x).val c :=
    (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hA : Continuous A := continuous_finsetSum _ fun k _ => continuous_const.mul (hx _ i)
  have hB : Continuous B := (continuous_finsetSum _ fun k _ => continuous_const.mul (hx _ j)).pow 2
  have hH : Continuous H := continuous_act _ _ _ _ _
  have hz : 0 < partition H := LeeYang.partition_pos hH
  have h3 : legCurvature (N := N) i j u v J κ g d (legTotal κ g) * partition H =
      ∫ σ, (A σ - B σ) * Real.exp (H σ) ∂prior I N := by
    have hi {F : (I → Spin N) → ℝ} (hF : Continuous F) :
        Integrable (fun σ => F σ * Real.exp (H σ)) (prior I N) :=
      (hF.mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [sub_mul]
    rw [integral_sub (hi hA) (hi hB), legCurvature, sub_mul]
    simp only [mean]
    rw [div_mul_cancel₀ _ hz.ne', div_mul_cancel₀ _ hz.ne']
  rw [show iteratedDeriv 2 (legValue (N := N) i j u v J κ g d) 0 =
    deriv (deriv (legValue (N := N) i j u v J κ g d)) 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one], h1, h2, legValue_zero, neg_mul,
    ← Complex.ofReal_mul, h3, ← integral_complex_ofReal, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [legMap_apply, legAction_zero, ← Complex.ofReal_exp]
  have h4 : (∑ k, (g k : ℂ) • (-(d k : ℂ)^2 • coordMap (N := N) (κ k) i)) σ = -(A σ : ℂ) := by
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, coordMap,
      ContinuousMap.coe_mk, A]
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h5 : legSlope (N := N) i j κ g d 0 σ * legSlope i j κ g d 0 σ = (B σ : ℂ) := by
    have h6 : legSlope (N := N) i j κ g d 0 σ = -((∑ k, g k * d k * (σ (κ k)).val j : ℝ) : ℂ) := by
      simp only [legSlope, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, smul_eq_mul, coordMap, ContinuousMap.coe_mk, zero_mul,
        Complex.cos_zero, Complex.sin_zero]
      push_cast
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h6]
    simp only [B]
    push_cast
    ring
  rw [h4, h5]
  push_cast
  ring

/-- The quadratic bound at a small imaginary angle. -/
theorem legValue_imaginary_le [DecidableEq I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hg : ∀ k, 0 ≤ g k) (hs : ∀ x, ∃ k, κ k = x ∧ 0 < g k)
    {D R C : ℝ} (hR : 0 < R) (hC : 0 < C) (hd : ∀ k, |d k| ≤ D) (hD : R * D < Real.pi / 2)
    (φ : I → ℝ) (hφ : ∀ y, |y| ≤ R → gaugeCost u v J κ g d φ y ≤ C) {t : ℝ} (ht : |t| < R/2) :
    ‖legValue (N := N) i j u v J κ g d (t * Complex.I)‖ ≤
      Real.exp (t^2 / 2 * legCurvature (N := N) i j u v J κ g d (legTotal κ g) +
        64 * C * (|t|/R)^4) * ‖legValue (N := N) i j u v J κ g d 0‖ := by
  let L := legValue (N := N) i j u v J κ g d
  have hz {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) R) : L z ≠ 0 := by
    refine legValue_ne_zero hij hJ hg hs fun k => ?_
    rw [abs_mul]
    have h1 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp hz).le
    exact (mul_le_mul h1 (hd k) (abs_nonneg _) hR.le).trans_lt hD
  have h0 : L 0 ≠ 0 := hz (Metric.mem_ball_self hR)
  have h0' : 0 < ‖L 0‖ := norm_pos_iff.mpr h0
  let f (z : ℂ) := (L 0)⁻¹ * L z
  have hf : Differentiable ℂ f := (differentiable_legValue (N := N) (i := i) (j := j) (u := u)
    (v := v) (J := J) (κ := κ) (g := g) (d := d)).const_mul _
  have hnorm (z : ℂ) : ‖f z‖ = ‖L z‖ / ‖L 0‖ := by
    simp only [f]
    rw [norm_mul, norm_inv, inv_mul_eq_div]
  have h2 : iteratedDeriv 2 f 0 =
      -((legCurvature (N := N) i j u v J κ g d (legTotal κ g) : ℝ) : ℂ) := by
    have h := iteratedDeriv_const_mul_field (n := 2) (x := (0:ℂ)) (L 0)⁻¹ L
    change iteratedDeriv 2 f 0 = _ at h
    rw [h, second_legValue]
    change (L 0)⁻¹ * (_ * L 0) = _
    field_simp
  have htn : ‖(t * Complex.I : ℂ)‖ = |t| := by simp
  have h := norm_le_exp_quadratic hf (inv_mul_cancel₀ h0) (fun z => by
      simp only [f, L, legValue_neg hij]) hR hC
    (fun z hz' => mul_ne_zero (inv_ne_zero h0) (hz hz')) (fun z hz' => by
      rw [hnorm, div_le_iff₀ h0']
      have h3 := norm_legValue_le (N := N) (u := u) (v := v) (κ := κ) (d := d) hij hJ hg φ z.re z.im
      rw [Complex.re_add_im] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hφ _ ?_)) h0'.le)
      exact (Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.mp hz').le)
    (z := t * Complex.I) (by rwa [htn])
  rw [hnorm, div_le_iff₀ h0', h2, htn] at h
  refine h.trans_eq (congrArg (fun x => Real.exp (x + _) * _) ?_)
  have h4 : -((legCurvature (N := N) i j u v J κ g d (legTotal κ g) : ℝ) : ℂ) / 2 *
      (t * Complex.I)^2 = ((t^2 / 2 * legCurvature (N := N) i j u v J κ g d (legTotal κ g) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [h4, Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
