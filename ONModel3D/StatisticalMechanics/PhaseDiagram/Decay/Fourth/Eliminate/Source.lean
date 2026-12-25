module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Bulge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A radial window in an annulus differs from its dilations of equal mass by Laplacians of
compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace MeasureTheory
open scoped ContDiff Laplacian

variable {a b c d A V : ℝ} {φ : ℝ → ℝ}

/-- The potential of a radial window. -/
def potential (φ : ℝ → ℝ) (b A : ℝ) : Space → ℝ := inverse (fun u => φ u - A * u) b

theorem Bulge.potential_const (h : Bulge a b c d φ A V) (u : ℝ) (hu : b ≤ u) :
    φ u - A * u = φ b - A * b := by rw [h.right u hu,h.right b le_rfl]; ring

theorem Bulge.potential_smooth (h : Bulge a b c d φ A V) (hb : 0 < b) :
    ContDiff ℝ ∞ (potential φ b A) :=
  inverse_smooth (h.smooth.sub (contDiff_const.mul contDiff_id)) hb h.potential_const

theorem Bulge.laplace_potential (h : Bulge a b c d φ A V) (hb : 0 < b) :
    Δ (potential φ b A) = wave φ := by
  have hc : ContDiff ℝ ∞ fun u => φ u - A * u := h.smooth.sub (contDiff_const.mul contDiff_id)
  unfold potential
  rw [laplace_inverse hc hb h.potential_const]
  have hd := h.smooth.differentiable (by simp)
  have hd' := (deriv_smooth h.smooth).differentiable (by simp)
  have h1 : deriv (fun u => φ u - A * u) = fun u => deriv φ u - A := funext fun u => by
    exact ((hd u).hasDerivAt.sub ((hasDerivAt_id u).const_mul A)).deriv.trans (by rw [mul_one])
  funext x
  rw [wave,wave,h1,deriv_sub_const]

theorem Bulge.potential_far (h : Bulge a b c d φ A V) (ha : 0 < a) {x : Space}
    (hx : a⁻¹ ≤ ‖x‖) : potential φ b A x = -A * ‖x‖⁻¹ := by
  have h0 : 0 < ‖x‖ := (inv_pos.mpr ha).trans_le hx
  rw [potential,inverse_of_ne (norm_pos_iff.mp h0),h.left _ (inv_le_of_inv_le₀ ha hx)]
  ring

/-- The difference of two dilations of equal mass is a Laplacian of compact support. -/
theorem Bulge.source (h : Bulge a b c d φ A V) (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : 0 < s) :
    ∃ q : Space → ℝ, Core (max 1 s⁻¹ * a⁻¹) q ∧ (∀ x, q (-x) = q x) ∧
      Δ q = fun x => s^3 * wave φ (s • x - 0) - wave φ x := by
  have hw := h.potential_smooth hb
  have hv : ContDiff ℝ ∞ fun x : Space => potential φ b A (s • x - 0) :=
    hw.comp ((contDiff_const_smul s).sub contDiff_const)
  have hz {x : Space} (hx : max 1 s⁻¹ * a⁻¹ < ‖x‖) :
      s * potential φ b A (s • x - 0) - potential φ b A x = 0 := by
    have p1 := inv_pos.mpr ha
    have h1 : a⁻¹ ≤ ‖x‖ := le_trans (le_mul_of_one_le_left p1.le (le_max_left _ _)) hx.le
    have h2 : a⁻¹ ≤ ‖s • x - 0‖ := by
      rw [sub_zero,norm_smul,Real.norm_of_nonneg hs.le,← inv_mul_le_iff₀ hs]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) p1.le).trans hx.le
    rw [h.potential_far ha h1,h.potential_far ha h2,sub_zero,norm_smul,Real.norm_of_nonneg hs.le,
      mul_inv]
    field_simp
    ring
  refine ⟨fun x => s * potential φ b A (s • x - 0) - potential φ b A x,
    ⟨⟨(contDiff_const.mul hv).sub hw,HasCompactSupport.intro (isCompact_closedBall (0:Space)
      (max 1 s⁻¹ * a⁻¹)) fun x hx => hz (by simpa using hx)⟩,fun x hx => not_lt.mp fun hn =>
        hx (hz hn)⟩,fun x => ?_,?_⟩
  · simp [potential,inverse,smul_neg]
  · have h1 : (fun x => s * potential φ b A (s • x - 0) - potential φ b A x) =
      (s • fun x => potential φ b A (s • x - 0)) - potential φ b A := rfl
    funext x
    have hv' : ContDiff ℝ ∞ (s • fun x : Space => potential φ b A (s • x - 0)) := hv.const_smul s
    rw [h1,ContDiffAt.laplacian_sub (hv'.contDiffAt.of_le (by simp))
      (hw.contDiffAt.of_le (by simp)),laplacian_smul _ (hv.contDiffAt.of_le (by simp)),
      Propagate.laplace_affine hw,h.laplace_potential hb,smul_eq_mul]
    ring

/-- A nonnegative bump in an annulus with its Laplacian controlled by the window. -/
theorem Bulge.exists_bump (h : Bulge a b c d φ A V) (hc : 0 < c) (hd : c < d) :
    ∃ (p : Space → ℝ) (C : ℝ), Core c⁻¹ p ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, p (-x) = p x) ∧
      0 < ∫ x, p x ∧ 0 < C ∧ ∀ x, |(Δ p) x| ≤ C * wave φ x := by
  have sb := bump_smooth c d
  have pd : 0 < d := hc.trans hd
  have hp : Smooth fun x => bump c d ‖x‖⁻¹ :=
    Smooth.inverse sb hc pd (fun u hu => bump_left hu) fun u hu => bump_right hu
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    (deriv_smooth (deriv_smooth sb)).continuous.continuousOn
  refine ⟨_,max C 1,⟨hp,fun x hx => ?_⟩,fun x => bump_nonneg _ _ _,fun x => by rw [norm_neg],?_,
    by positivity,fun x => ?_⟩
  · by_contra hn
    exact hx (bump_left (inv_le_of_inv_le₀ hc (not_le.mp hn).le))
  · have hm : 0 < (c+d)/2 := by positivity
    let y : Space := ((c+d)/2)⁻¹ • EuclideanSpace.single 0 1
    have hy : ‖y‖ = ((c+d)/2)⁻¹ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le]; simp
    refine hp.smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hp.compact
      (fun x => bump_nonneg _ _ _) (x := y) ?_
    rw [hy,inv_inv]
    exact (bump_pos (by linarith) (by linarith)).ne'
  · rw [laplace_inverse_compact sb hc pd (fun u hu => bump_left hu) fun u hu => bump_right hu]
    unfold wave
    rw [abs_mul,abs_of_nonneg (show 0 ≤ ‖x‖⁻¹^4 by positivity),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn := h.convex ‖x‖⁻¹
    rcases lt_or_ge ‖x‖⁻¹ c with h1 | h1
    · rw [second_zero_of_eventually (c := 0) (d := 0),abs_zero]
      · positivity
      · filter_upwards [Iio_mem_nhds h1] with v hv
        rw [bump_left (le_of_lt hv)]; ring
    rcases lt_or_ge d ‖x‖⁻¹ with h2 | h2
    · rw [second_zero_of_eventually (c := 0) (d := 0),abs_zero]
      · positivity
      · filter_upwards [Ioi_mem_nhds h2] with v hv
        rw [bump_right (le_of_lt hv)]; ring
    · have h3 : |deriv (deriv (bump c d)) ‖x‖⁻¹| ≤ C := hC _ ⟨h1,h2⟩
      have h4 := h.below _ h1 h2
      exact (h3.trans (le_max_left C 1)).trans (le_mul_of_one_le_right (by positivity) h4)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
