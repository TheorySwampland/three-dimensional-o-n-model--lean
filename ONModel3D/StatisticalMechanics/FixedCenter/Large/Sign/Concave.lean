module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Approximation
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! The second derivatives of a concave function are nonpositive up to the boundary
of the ball, and a polynomial with nearby second derivatives is almost
concave, uniform-phase-diagram/center/sign.md, lines 95 and 110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MvPolynomial Metric Set
open scoped Topology ContDiff

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → ℝ} {O : Set E}

theorem nonpos_of_antitone {f : ℝ → ℝ} {m r : ℝ} (hr : 0 < r) (hf : HasDerivAt f m 0)
    (h : ∀ s ∈ Ioo 0 r, f s ≤ f 0) : m ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (by simp)).mp
    hf.hasDerivWithinAt
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h s hs)) hs.1.le

theorem contDiffOn_slope (hO : IsOpen O) (hU : ContDiffOn ℝ 2 U O) (d : E) :
    ContDiffOn ℝ 1 (fun y => fderiv ℝ U y d) O :=
  (hU.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply contDiffOn_const

theorem second_nonpos_interior (hO : IsOpen O) (hB : closedBall (0:E) 1 ⊆ O)
    (hU : ContDiffOn ℝ 2 U O) (hc : ConcaveOn ℝ (closedBall (0:E) 1) U) {z : E}
    (hz : z ∈ ball (0:E) 1) (d : E) : fderiv ℝ (fun y => fderiv ℝ U y d) z d ≤ 0 := by
  let l (s : ℝ) : E := z + s • d
  have hl (s : ℝ) : HasDerivAt l d s :=
    (((hasDerivAt_id' s).smul_const d).const_add z).congr_deriv (one_smul ℝ d)
  have hlc : Continuous l := by fun_prop
  have h0 : l 0 = z := by simp [l]
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hlc) 0 (by
    rw [mem_preimage, h0]
    exact hz)
  have hin (s : ℝ) (hs : s ∈ Ioo (-r) r) : l s ∈ ball (0:E) 1 :=
    hr' (by simpa [abs_lt] using hs)
  have hdU (s : ℝ) (hs : s ∈ Ioo (-r) r) : HasDerivAt (fun s => U (l s)) (fderiv ℝ U (l s) d) s := by
    have h1 := (hU.differentiableOn (by norm_num)).differentiableAt
      (hO.mem_nhds (hB (ball_subset_closedBall (hin s hs))))
    exact h1.hasFDerivAt.comp_hasDerivAt s (hl s)
  have hcc : ConcaveOn ℝ (Ioo (-r) r) fun s => U (l s) := by
    refine ⟨convex_Ioo _ _, fun x hx y hy α β hα hβ hαβ => ?_⟩
    have h1 := hc.2 (ball_subset_closedBall (hin x hx)) (ball_subset_closedBall (hin y hy))
      hα hβ hαβ
    refine h1.trans_eq (congrArg U ?_)
    simp only [l, smul_add, smul_smul, smul_eq_mul, add_smul]
    have h2 : α • z + β • z = z := by rw [← add_smul, hαβ, one_smul]
    rw [add_add_add_comm, h2]
  have hanti := hcc.antitoneOn_deriv fun s hs => (hdU s hs).differentiableAt
  have h2 : HasDerivAt (fun s => fderiv ℝ U (l s) d) (fderiv ℝ (fun y => fderiv ℝ U y d) z d) 0 := by
    have h3 := ((contDiffOn_slope hO hU d).differentiableOn one_ne_zero).differentiableAt
      (hO.mem_nhds (hB (ball_subset_closedBall hz)))
    rw [← h0] at h3
    have h4 := h3.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hl 0)
    rwa [h0] at h4
  have h00 : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  refine nonpos_of_antitone hr h2 fun s hs => ?_
  have hs' : s ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans hs.1, hs.2⟩
  have h5 := hanti h00 hs' hs.1.le
  rwa [(hdU s hs').deriv, (hdU 0 h00).deriv] at h5

theorem second_nonpos (hO : IsOpen O) (hB : closedBall (0:E) 1 ⊆ O)
    (hU : ContDiffOn ℝ 2 U O) (hc : ConcaveOn ℝ (closedBall (0:E) 1) U) {z : E}
    (hz : z ∈ closedBall (0:E) 1) (d : E) : fderiv ℝ (fun y => fderiv ℝ U y d) z d ≤ 0 := by
  have h1 : ContinuousOn (fun y => fderiv ℝ (fun y => fderiv ℝ U y d) y d) O :=
    ((contDiffOn_slope hO hU d).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply
      continuousOn_const
  have h2 : ContinuousAt (fun y => fderiv ℝ (fun y => fderiv ℝ U y d) y d) z :=
    h1.continuousAt (hO.mem_nhds (hB hz))
  have h3 : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
    have h4 : Continuous fun t : ℝ => t • z := by fun_prop
    have h5 := h4.tendsto 1
    rw [one_smul] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (h2.tendsto.comp h3) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  refine second_nonpos_interior hO hB hU hc ?_ d
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  have h6 := mem_closedBall_zero_iff.mp hz
  nlinarith only [ht.1, ht.2, h6, norm_nonneg z]

end Normed

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {U : EuclideanSpace ℝ κ → ℝ}
  {O : Set (EuclideanSpace ℝ κ)}

/-- The quadratic form of the second derivatives in coordinates. -/
theorem second_eq (hO : IsOpen O) (hU : ContDiffOn ℝ 2 U O) {z : EuclideanSpace ℝ κ} (hz : z ∈ O)
    (d : κ → ℝ) : fderiv ℝ (fun y => fderiv ℝ U y (WithLp.toLp 2 d)) z (WithLp.toLp 2 d) =
      ∑ k, ∑ l, d k * d l * fderiv ℝ (fun y => fderiv ℝ U y (EuclideanSpace.single k 1)) z
        (EuclideanSpace.single l 1) := by
  have hd : (WithLp.toLp 2 d : EuclideanSpace ℝ κ) =
      ∑ k, d k • EuclideanSpace.single k (1:ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun y => fderiv ℝ U y (WithLp.toLp 2 d)) =
      fun y => ∑ k, d k * fderiv ℝ U y (EuclideanSpace.single k 1) := by
    funext y
    rw [hd, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have h2 (k : κ) : DifferentiableAt ℝ (fun y => fderiv ℝ U y (EuclideanSpace.single k 1)) z :=
    ((contDiffOn_slope hO hU _).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hz)
  rw [h1, fderiv_fun_sum fun k _ => (h2 k).const_mul (d k), _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_const_mul (h2 k), _root_.smul_apply, hd, map_sum, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_assoc]

/-- A polynomial with second derivatives close to those of a concave function. -/
theorem bend_le (hO : IsOpen O) (hB : closedBall 0 1 ⊆ O) (hU : ContDiffOn ℝ 2 U O)
    (hc : ConcaveOn ℝ (closedBall 0 1) U) {P : MvPolynomial κ ℝ} {δ : ℝ}
    {z : EuclideanSpace ℝ κ} (hz : z ∈ closedBall (0 : EuclideanSpace ℝ κ) 1)
    (h : ∀ k l, |value (pderiv l (pderiv k P)) z - fderiv ℝ (fun y => fderiv ℝ U y
      (EuclideanSpace.single k 1)) z (EuclideanSpace.single l 1)| ≤ δ) (d : κ → ℝ) :
    ∑ k, ∑ l, d k * d l * value (pderiv l (pderiv k P)) z ≤
      Fintype.card κ * δ * ∑ k, d k ^ 2 := by
  have h1 := second_nonpos hO hB hU hc hz (WithLp.toLp 2 d)
  rw [second_eq hO hU (hB hz)] at h1
  have h2 : ∑ k, ∑ l, d k * d l * value (pderiv l (pderiv k P)) z -
      ∑ k, ∑ l, d k * d l * fderiv ℝ (fun y => fderiv ℝ U y (EuclideanSpace.single k 1)) z
        (EuclideanSpace.single l 1) ≤ ∑ k, ∑ l, δ * ((d k ^ 2 + d l ^ 2) / 2) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have h0 : 0 ≤ δ := (abs_nonneg _).trans (h k l)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h k l) (abs_nonneg _)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) h0
    · nlinarith only [sq_nonneg (d k + d l)]
    · nlinarith only [sq_nonneg (d k - d l)]
  have h3 : ∑ k, ∑ l, δ * ((d k ^ 2 + d l ^ 2) / 2) = Fintype.card κ * δ * ∑ k, d k ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  linarith only [h1, h2, h3]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
