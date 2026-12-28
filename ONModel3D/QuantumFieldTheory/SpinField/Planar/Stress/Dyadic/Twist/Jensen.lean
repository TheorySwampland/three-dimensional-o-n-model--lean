module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Poisson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# From the location of the angular zeros to a quarter-turn bound

The finite sum in Poisson–Jensen supplies one canonical factor for each
zero in a disk. The remaining boundary error vanishes as its radius tends
to infinity because the positive logarithm has sublinear growth.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

variable {f : ℂ → ℂ} {R t : ℝ}

/-- Real zeros beyond the antipodal point, in the coordinate `1 - cos θ`. -/
def Located (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, f z = 0 → ∃ x : ℝ, 2 ≤ x ∧ z = x

theorem Located.ne (h : Located f) (ht : t ≤ 1) : f t ≠ 0 := by
  intro hz
  obtain ⟨x, hx, he⟩ := h _ hz
  linarith only [Complex.ofReal_injective he, ht, hx]

private def correction (f : ℂ → ℂ) (R : ℝ) (w : ℂ) :=
  ∑ᶠ i, (divisor f (ball 0 R) i : ℝ) * log ‖Complex.canonicalFactor R i w‖

private theorem correction_bound (hf : AnalyticOnNhd ℂ f Set.univ) (hl : Located f)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (correction f R 1 - correction f R 0) ≤
      2 * (correction f R t - correction f R 0) := by
  classical
  have hbl := hf.mono (subset_univ (ball (0 : ℂ) R))
  have hcl := hf.mono (subset_univ (closedBall (0 : ℂ) R))
  let d := divisor f (ball 0 R)
  let hd := hcl.meromorphicOn.divisor_ball_support_finite
  let S := hd.toFinset
  have he (w : ℂ) : correction f R w =
      ∑ i ∈ S, (d i : ℝ) * log ‖Complex.canonicalFactor R i w‖ := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro z hz
    change z ∈ hd.toFinset
    refine hd.mem_toFinset.mpr ?_
    intro he
    apply hz
    simp [show divisor f (ball 0 R) z = 0 from he]
  rw [he, he, he, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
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
  obtain ⟨x, hx, rfl⟩ := hl z hzf
  have hx' : 0 < x := by linarith
  have hR : x < R := by simpa [mem_ball, abs_of_pos hx'] using hzm
  have hd' : 0 ≤ d x := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hbl _
  rw [← mul_sub, ← mul_sub, mul_left_comm, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (factor_bound hx hR ht ht') (by exact_mod_cast hd')

private theorem jensen_error (hf : AnalyticOnNhd ℂ f Set.univ)
    (h0 : f 0 ≠ 0) {M : ℝ} (hR : 2 ≤ R)
    (hM : 0 ≤ M) (hm : ∀ z ∈ sphere (0 : ℂ) |R|, log ‖f z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hn : f w ≠ 0) :
    |log ‖f w‖ + correction f R w - circleAverage (fun z => log ‖f z‖) 0 R| ≤
      4 / R * (2 * M - log ‖f 0‖) := by
  have hR' : 0 < R := by linarith
  have hd := hf.mono (subset_univ (closedBall (0 : ℂ) R))
  have hi := (hf.mono (subset_univ (sphere (0 : ℂ) |R|))).meromorphicOn.circleIntegrable_log_norm
  have hu := hf.mono (subset_univ (closedBall (0 : ℂ) |R|))
  have hwb : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have hwf := hf w (mem_univ _)
  have he := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hwb
    (hwf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn) hd.meromorphicOn
  simp only [hwf.meromorphicTrailingCoeffAt_of_ne_zero hn, sub_zero] at he
  rw [he, correction, sub_add_cancel]
  exact (poisson_error hR hw hi hM hm).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mean_lower hR' hu h0) _) (by positivity))

private theorem quarter_finite (hf : AnalyticOnNhd ℂ f Set.univ) (hl : Located f)
    {M : ℝ} (hR : 2 ≤ R) (hM : 0 ≤ M)
    (hm : ∀ z ∈ sphere (0 : ℂ) |R|, log ‖f z‖ ≤ M)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (log ‖f 0‖ - log ‖f 1‖) ≤
      2 * (log ‖f 0‖ - log ‖f t‖) + 6 * (4 / R * (2 * M - log ‖f 0‖)) := by
  have h0 : f 0 ≠ 0 := by simpa using hl.ne zero_le_one
  have h1 : f 1 ≠ 0 := by simpa using hl.ne (t := 1) le_rfl
  have h₀ := abs_le.mp (jensen_error hf h0 hR hM hm (by simp) h0)
  have h₁ := abs_le.mp (jensen_error hf h0 hR hM hm (by simp) h1)
  have h₂ := abs_le.mp (jensen_error hf h0 hR hM hm (by simpa [abs_of_nonneg ht]) (hl.ne ht'))
  have he : 0 ≤ 4 / R * (2 * M - log ‖f 0‖) := by linarith only [h₀.1, h₀.2]
  linarith only [correction_bound (R := R) hf hl ht ht', h₀.1, h₂.2,
    mul_le_mul_of_nonneg_left h₀.2 ht, mul_le_mul_of_nonneg_left h₁.1 ht,
    mul_le_of_le_one_left he ht']

/-- The balanced two-source action grows at most linearly in the
square root of the distance to the parallel point. -/
def Growth (f : ℂ → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 2 ≤ u → ∀ z : ℂ, ‖z‖ = u ^ 2 → log ‖f z‖ ≤ K * u

theorem quarter_le (hf : AnalyticOnNhd ℂ f Set.univ) (hl : Located f) (hg : Growth f)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (log ‖f 0‖ - log ‖f 1‖) ≤ 2 * (log ‖f 0‖ - log ‖f t‖) := by
  obtain ⟨K, hK, hg⟩ := hg
  let A := 2 * (log ‖f 0‖ - log ‖f t‖)
  let b := log ‖f 0‖
  have hlim : Tendsto (fun u : ℝ => A + 24 * (2 * K * u⁻¹ - b * u⁻¹ ^ 2)) atTop (𝓝 A) := by
    have hc := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] using
      (((hc.const_mul (2 * K)).sub ((hc.pow 2).const_mul b)).const_mul 24).const_add A
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  have hu' : 0 < u := by linarith
  have hu'' : 2 ≤ u ^ 2 := by nlinarith only [hu]
  have hm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |u ^ 2|) : log ‖f z‖ ≤ K * u := by
    exact hg u hu z (by simpa [mem_sphere, abs_of_nonneg (sq_nonneg u)] using hz)
  refine (quarter_finite hf hl hu'' (mul_nonneg hK hu'.le) hm ht ht').trans_eq ?_
  dsimp only [A, b]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
