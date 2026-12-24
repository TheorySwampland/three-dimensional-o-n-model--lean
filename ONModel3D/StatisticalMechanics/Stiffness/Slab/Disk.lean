module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! An even entire function without zeros in a disc is there close to the
exponential of its quadratic part. The error is of fourth order in the ratio
of the distance to the radius and linear in the logarithm of the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open Metric Set Filter
open scoped Topology


/-- A logarithm on a disc without zeros, symmetrized under the reflection. -/
private theorem exists_even_log {f : ℂ → ℂ} {R : ℝ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (he : ∀ z, f (-z) = f z) (hR : 0 < R) (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 R) ∧ L 0 = 0 ∧ (∀ z, L (-z) = L z) ∧
      (∀ z ∈ ball (0:ℂ) R, ‖f z‖ = Real.exp (L z).re) ∧
      iteratedDeriv 2 L 0 = iteratedDeriv 2 f 0 := by
  let B := ball (0:ℂ) R
  have hB0 : (0:ℂ) ∈ B := mem_ball_self hR
  have hneg {z : ℂ} (hz : z ∈ B) : -z ∈ B := by simpa [B] using hz
  have hd : Differentiable ℂ (deriv f) := fun z =>
    ((hf.differentiableOn.analyticOnNhd isOpen_univ).deriv z (mem_univ z)).differentiableAt
  have hg : DifferentiableOn ℂ (fun z => deriv f z / f z) B := fun z hz =>
    ((hd z).fun_div (hf z) (hn z hz)).differentiableWithinAt
  obtain ⟨M, hM0, hM⟩ := hg.isExactOn_ball.with_val_at 0 0
  have hMd : DifferentiableOn ℂ M B := fun z hz => (hM z hz).differentiableAt.differentiableWithinAt
  have hfM (z : ℂ) (hz : z ∈ B) : f z = Complex.exp (M z) := by
    have h1 (w : ℂ) (hw : w ∈ B) : HasDerivAt (fun w => f w * Complex.exp (-M w)) 0 w := by
      refine ((hf w).hasDerivAt.fun_mul (hM w hw).fun_neg.cexp).congr_deriv ?_
      field_simp [hn w hw]
      ring
    have h2 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) R).isPreconnected
      (fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (h1 w hw).deriv) hz hB0
    simp only [hM0, h0, neg_zero, Complex.exp_zero, mul_one] at h2
    rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h2
    exact h2
  have hre (z : ℂ) (hz : z ∈ B) : ‖f z‖ = Real.exp (M z).re := by
    rw [hfM z hz, Complex.norm_exp]
  have hsym (z : ℂ) (hz : z ∈ B) : (M (-z)).re = (M z).re :=
    Real.exp_injective ((hre _ (hneg hz)).symm.trans ((congrArg _ (he z)).trans (hre z hz)))
  have hMa : AnalyticAt ℂ M 0 := hMd.analyticAt (isOpen_ball.mem_nhds hB0)
  have hf1 : deriv f 0 = 0 := by
    have h := congrArg (fun g : ℂ → ℂ => deriv g 0) (funext he : (fun z => f (-z)) = f)
    simp only [deriv_comp_neg, neg_zero] at h
    exact self_eq_neg.mp h.symm
  have hM2 : iteratedDeriv 2 M 0 = iteratedDeriv 2 f 0 := by
    have h1 : deriv M =ᶠ[𝓝 0] fun z => deriv f z / f z :=
      (isOpen_ball.eventually_mem hB0).mono fun z hz => (hM z hz).deriv
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [h1.deriv_eq, deriv_fun_div (hd 0) (hf 0) (hn 0 hB0), h0, hf1]
    simp
  refine ⟨fun z => (M z + M (-z)) / 2, ?_, by simp [hM0], fun z => by dsimp only; rw [neg_neg, add_comm],
    fun z hz => ?_, ?_⟩
  · exact (hMd.add (hMd.comp differentiable_neg.differentiableOn fun z hz => hneg hz)).div_const _
  · rw [hre z hz]
    congr 1
    have h := hsym z hz
    simp only [Complex.div_ofNat_re, Complex.add_re, h]
    ring
  · have hc : ContDiffAt ℂ 2 M 0 := hMa.contDiffAt
    have hc' : ContDiffAt ℂ 2 (fun z => M (-z)) 0 :=
      (show ContDiffAt ℂ 2 M (-0) by rwa [neg_zero]).comp 0 contDiff_neg.contDiffAt
    simp only [div_eq_mul_inv]
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_add hc hc', iteratedDeriv_comp_neg,
      neg_zero, hM2]
    simp only [even_two, Even.neg_pow, one_pow, one_smul]
    ring

/-- The modulus of an even function without zeros in a disc is at most the exponential
of its quadratic part up to a term of fourth order. -/
theorem norm_le_exp_quadratic {f : ℂ → ℂ} {R K : ℝ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (he : ∀ z, f (-z) = f z) (hR : 0 < R) (hK : 0 < K) (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ Real.exp K) {z : ℂ} (hz : ‖z‖ < R/2) :
    ‖f z‖ ≤ Real.exp ((iteratedDeriv 2 f 0 / 2 * z^2).re + 64 * K * (‖z‖/R)^4) := by
  obtain ⟨L, hL, hL0, hLe, hLf, hL2⟩ := exists_even_log hf h0 he hR hn
  have hr : 0 < R/2 := half_pos hR
  have hsub : closedBall (0:ℂ) (R/2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  have hbound (w : ℂ) (hw : w ∈ closedBall (0:ℂ) (R/2)) : ‖L w‖ ≤ 2 * K := by
    have hw' : ‖w‖ ≤ R/2 := mem_closedBall_zero_iff.mp hw
    have h := Complex.borelCaratheodory_zero hK hL (fun w hw => (by
      have h := (hLf w hw).symm.trans_le (hb w hw)
      exact Real.exp_le_exp.mp h : (L w).re ≤ K)) hR (hsub hw) hL0
    refine h.trans ((div_le_iff₀ (by linarith only [hw', hR])).mpr ?_)
    nlinarith only [hw', hK]
  let c := iteratedDeriv 2 L 0 / 2
  have hcb : ‖c‖ * (R/2)^2 ≤ 2 * K := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
      ⟨hL.mono (ball_subset_closedBall.trans hsub),
        (hL.continuousOn.mono ((closure_ball_subset_closedBall).trans hsub))⟩
      (fun w hw => hbound w (sphere_subset_closedBall hw))
    have h1 : ‖c‖ = ‖iteratedDeriv 2 L 0‖ / 2 := by simp [c]
    rw [h1, div_mul_eq_mul_div, div_le_iff₀ two_pos]
    have h2 := (le_div_iff₀ (pow_pos hr 2)).mp h
    refine h2.trans_eq ?_
    norm_num
    ring
  let G (w : ℂ) := L w - c * w^2
  have hG : DifferentiableOn ℂ G (ball 0 R) :=
    hL.sub ((differentiable_id.pow 2).const_mul c).differentiableOn
  have hG0 : G 0 = 0 := by simp [G, hL0]
  have hLa : AnalyticAt ℂ L 0 := hL.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hGa : AnalyticAt ℂ G 0 := hG.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hodd (n : ℕ) (hn : Odd n) : iteratedDeriv n L 0 = 0 := by
    have h := iteratedDeriv_comp_neg n L 0
    rw [show (fun x => L (-x)) = L from funext hLe, neg_zero, hn.neg_one_pow, neg_one_smul] at h
    exact self_eq_neg.mp h
  have hzero (n : ℕ) (hn : n < 4) : iteratedDeriv n G 0 = 0 := by
    have h1 : iteratedDeriv n G 0 = iteratedDeriv n L 0 - c * iteratedDeriv n (fun w => w^2) 0 := by
      rw [← iteratedDeriv_const_mul_field]
      exact iteratedDeriv_fun_sub hLa.contDiffAt (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
    rw [h1, iteratedDeriv_fun_pow_zero]
    interval_cases n
    · simp [hL0]
    · simp [hodd 1 odd_one]
    · simp [c]
    · simp [hodd 3 (by decide)]
  have hord := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 4) hGa).mpr hzero
  have hsmall : (fun w => G w - G 0) =o[𝓝 0] fun w : ℂ => ‖w - 0‖ ^ 3 := by
    obtain ⟨g, hg, hgG⟩ := (natCast_le_analyticOrderAt hGa).mp hord
    have h1 : (fun w => G w - G 0) =ᶠ[𝓝 0] fun w => w^4 * g w := by
      filter_upwards [hgG] with w hw
      rw [hw, hG0, sub_zero, sub_zero, smul_eq_mul]
    refine h1.trans_isLittleO ?_
    have h2 : (fun w : ℂ => w^4 * g w) =O[𝓝 0] fun w => ‖w‖^4 := by
      have h3 : (fun w : ℂ => w^4) =O[𝓝 0] fun w => ‖w‖^4 := by
        refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
        simp
      simpa using h3.mul (hg.continuousAt.isBigO_one ℝ)
    refine h2.trans_isLittleO ?_
    simp only [sub_zero]
    have h4 : Tendsto (fun w : ℂ => ‖w‖) (𝓝 0) (𝓝 0) := by simpa using (continuous_norm (E := ℂ)).tendsto 0
    exact (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 3 < 4 by norm_num)).comp_tendsto h4
  have hmap : MapsTo G (ball 0 (R/2)) (closedBall (G 0) (4*K)) := by
    intro w hw
    have hw' : ‖w‖ < R/2 := mem_ball_zero_iff.mp hw
    rw [hG0, mem_closedBall_zero_iff]
    have h1 : ‖c * w^2‖ ≤ 2 * K := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le 2)
        (norm_nonneg _)).trans hcb
    refine (norm_sub_le _ _).trans ?_
    linarith only [h1, hbound w (ball_subset_closedBall hw)]
  have hz' : z ∈ ball (0:ℂ) (R/2) := mem_ball_zero_iff.mpr hz
  have hS := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 3)
    (hG.mono (ball_subset_closedBall.trans hsub)) hmap hsmall hz'
  rw [hG0, dist_zero_right, dist_zero_right] at hS
  rw [hLf z (hsub (ball_subset_closedBall hz'))]
  refine Real.exp_le_exp.mpr ?_
  have h5 : L z = iteratedDeriv 2 f 0 / 2 * z^2 + G z := by
    simp only [G, c, hL2]
    ring
  rw [h5, Complex.add_re]
  refine add_le_add_right (((Complex.re_le_norm _).trans hS).trans_eq ?_) _
  rw [show ‖z‖ / (R/2) = 2 * (‖z‖ / R) by ring]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
