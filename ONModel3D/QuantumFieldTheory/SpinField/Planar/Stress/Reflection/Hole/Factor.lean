module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Jensen
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Jensen
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Convexity of the logarithmic correction

In the half-defect variable, the Lee–Yang zeros lie to the right of the
whole physical interval. Each factor of the Poisson–Jensen correction
has a supporting affine function at every interior point.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open Angle Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

variable {a R : ℝ}

private theorem factor_abs (ha : 1 ≤ a) (hR : a < R) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ‖Complex.canonicalFactor R a x‖ = (R ^ 2 - a * x) / (R * (a - x)) := by
  have ha' : 0 < a := by linarith
  have hR' := ha'.trans hR
  have hu : 0 < a - x := sub_pos.mpr (hx.2.trans_le ha)
  have hv : 0 < R ^ 2 - a * x := by
    nlinarith only [mul_lt_mul_of_pos_left (hx.2.trans_le ha) ha', sq_lt_sq' (by linarith) hR]
  rw [Complex.canonicalFactor_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos hv, abs_of_pos hR', abs_sub_comm, abs_of_pos hu]

private theorem factor_tangent (ha : 1 ≤ a) (hR : a < R) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    (R ^ 2 - a ^ 2) / ((R ^ 2 - a * x) * (a - x)) * (y - x) ≤
      log ‖Complex.canonicalFactor R a y‖ - log ‖Complex.canonicalFactor R a x‖ := by
  have ha' : 0 < a := by linarith
  have hR' := ha'.trans hR
  have hx' : 0 < a - x := sub_pos.mpr (hx.2.trans_le ha)
  have hy' : 0 < a - y := sub_pos.mpr (hy.2.trans_le ha)
  have hz : 0 < R ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hR)
  have hu : 0 < R ^ 2 - a * x := by nlinarith only [hz, mul_pos ha' hx']
  have hv : 0 < R ^ 2 - a * y := by nlinarith only [hz, mul_pos ha' hy']
  rw [factor_abs ha hR hx, factor_abs ha hR hy, ← log_div (by positivity) (by positivity)]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [← sub_nonneg]
  have h := show 0 ≤ (R ^ 2 - a ^ 2) * a * (y - x) ^ 2 /
      ((a - x) * (R ^ 2 - a * y) * (R ^ 2 - a * x)) by positivity
  exact h.trans_eq (by field_simp; ring)

private theorem weighted {p q x y z f g h d : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p + q = 1) (hz : z = p * x + q * y)
    (hx : d * (x - z) ≤ f - h) (hy : d * (y - z) ≤ g - h) :
    h ≤ p * f + q * g := by
  have hu : p * (d * (x - z)) + q * (d * (y - z)) = 0 := by
    calc
      _ = d * ((p * x + q * y) - (p + q) * z) := by ring
      _ = 0 := by rw [← hz, he, one_mul, sub_self, mul_zero]
  linarith only [hu, mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hq,
    congrArg (· * h) he]

theorem factor_convex (ha : 1 ≤ a) (hR : a < R) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun x => log ‖Complex.canonicalFactor R a x‖) := by
  refine ⟨convex_Ico _ _, fun x hx y hy p q hp hq he => ?_⟩
  have hz := convex_Ico (0 : ℝ) 1 hx hy hp hq he
  exact weighted hp hq he rfl (factor_tangent ha hR hz hx) (factor_tangent ha hR hz hy)

def ZerosBeyond (f : ℂ → ℂ) : Prop := ∀ z, f z = 0 → ∃ a : ℝ, 1 ≤ a ∧ z = a

theorem ZerosBeyond.ne {f : ℂ → ℂ} (hl : ZerosBeyond f) {x : ℝ} (hx : x < 1) : f x ≠ 0 := by
  intro he
  obtain ⟨a, ha, he⟩ := hl _ he
  exact hx.not_ge ((Complex.ofReal_injective he).symm ▸ ha)

private theorem correction_convex {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (R : ℝ) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun x => correction f R x) := by
  classical
  have hbl := hf.mono (subset_univ (ball (0 : ℂ) R))
  have hcl := hf.mono (subset_univ (closedBall (0 : ℂ) R))
  let d := divisor f (ball 0 R)
  have hd := hcl.meromorphicOn.divisor_ball_support_finite
  let S := hd.toFinset
  have he (w : ℂ) : correction f R w =
      ∑ i ∈ S, (d i : ℝ) * log ‖Complex.canonicalFactor R i w‖ := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro z hz
    refine hd.mem_toFinset.mpr ?_
    intro he
    apply hz
    simp [show divisor f (ball 0 R) z = 0 from he]
  refine ⟨convex_Ico _ _, fun x hx y hy p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, he, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have hzd : d z ≠ 0 := hd.mem_toFinset.mp hz
  have hzm := d.supportWithinDomain hzd
  have hzf : f z = 0 := by
    by_contra hn
    apply hzd
    change divisor f _ z = 0
    rw [hbl.meromorphicOn.divisor_apply hzm,
      (hbl _ hzm).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn]
    simp
  obtain ⟨a, ha, rfl⟩ := hl z hzf
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hR : a < R := by simpa [mem_ball, abs_of_nonneg ha'] using hzm
  have hd' : 0 ≤ d a := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hbl _
  exact ((factor_convex ha hR).smul (by exact_mod_cast hd' : 0 ≤ (d a : ℝ))).2 hx hy hp hq hpq

private theorem converge {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hg : Growth f) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun u : ℝ =>
      circleAverage (fun z => log ‖f z‖) 0 (u ^ 2) - correction f (u ^ 2) x)
      atTop (𝓝 (log ‖f x‖)) := by
  obtain ⟨K, hK, hg⟩ := hg
  let b := log ‖f 0‖
  have hlim : Tendsto (fun u : ℝ => 4 * (2 * K * u⁻¹ - b * u⁻¹ ^ 2)) atTop (𝓝 0) := by
    have hc := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using
      (((hc.const_mul (2 * K)).sub ((hc.pow 2).const_mul b)).const_mul 4)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  have hu' : 0 < u := by linarith
  have hu'' : 2 ≤ u ^ 2 := by nlinarith only [hu]
  have hm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |u ^ 2|) : log ‖f z‖ ≤ K * u :=
    hg u hu z (by simpa [mem_sphere, abs_of_nonneg (sq_nonneg u)] using hz)
  have h0 : f 0 ≠ 0 := by simpa using hl.ne zero_lt_one
  rw [dist_comm, Real.dist_eq, sub_sub_eq_add_sub]
  exact (jensen_error hf h0 hu'' (mul_nonneg hK hu'.le) hm
    (by simpa [abs_of_nonneg hx.1] using hx.2.le) (hl.ne hx.2)).trans_eq
    (by unfold b; field_simp)

theorem half_concave {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hg : Growth f) :
    ConcaveOn ℝ (Ico (0 : ℝ) 1) (fun x => log ‖f x‖) := by
  refine ⟨convex_Ico _ _, fun x hx y hy p q hp hq he => ?_⟩
  have hz := convex_Ico (0 : ℝ) 1 hx hy hp hq he
  have h₁ := ((converge hf hl hg hx).const_mul p).add ((converge hf hl hg hy).const_mul q)
  refine le_of_tendsto_of_tendsto h₁ (converge hf hl hg hz) (Eventually.of_forall fun u => ?_)
  have h₂ := (correction_convex hf hl (u ^ 2)).2 hx hy hp hq he
  have h₃ := congrArg (· * circleAverage (fun z => log ‖f z‖) 0 (u ^ 2)) he
  simp only [smul_eq_mul] at h₂ ⊢
  linarith only [h₂, h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
