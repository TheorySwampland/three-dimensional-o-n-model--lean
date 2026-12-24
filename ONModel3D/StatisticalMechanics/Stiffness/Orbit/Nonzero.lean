module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Laplace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The boundary functional does not vanish for a suitable current. Along a ray the
potential of a nonnegative bump is positive and tends to zero, so it is not affine.
Its second normal derivative is the normal slope of a translate of the bump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped ContDiff Topology

/-- The point at the height `s` above the origin. -/
def ray (s : ℝ) : Point 2 := s • Pi.single 0 1

theorem norm_ray (s : ℝ) : ‖ray s‖ = |s| := by
  rw [ray, norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]

theorem hasDerivAt_ray (s : ℝ) : HasDerivAt ray (Pi.single 0 1) s := by
  have h := (hasDerivAt_id s).smul_const (Pi.single 0 1 : Point 2)
  rw [one_smul] at h
  exact h

variable {v : RealTest}

theorem hasDerivAt_potential_ray (hv : HasCompactSupport (⇑v)) (s : ℝ) :
    HasDerivAt (fun s => potential v (ray s)) (potential (axisDerivative 0 v) (ray s)) s := by
  have h := ((contDiff_potential hv).differentiable (by simp) (ray s)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_ray s)
  rw [fderiv_potential hv] at h
  exact h

/-- The potential of a nonnegative bump is positive away from the origin. -/
theorem potential_pos (hv : HasCompactSupport (⇑v)) (h0 : ∀ x, 0 ≤ v x) (h1 : v 0 ≠ 0) {x : Point 2}
    (hx : x ≠ 0) : 0 < potential v x := by
  refine (integral_pos_iff_support_of_nonneg (fun t => mul_nonneg (kernel_nonneg t) (h0 _))
    (integrable_potential hv x)).mpr ?_
  let U : Set (Point 2) := {t | t ≠ 0} ∩ {t | v (x - t) ≠ 0}
  have hU : IsOpen U := isOpen_ne.inter
    (isOpen_ne_fun (v.continuous.comp (continuous_const.sub continuous_id)) continuous_const)
  have hxU : x ∈ U := ⟨hx, by simpa using h1⟩
  refine (hU.measure_pos volume ⟨x, hxU⟩).trans_le (measure_mono fun t ht => ?_)
  have h2 : 0 < Real.sqrt (∑ i, t i ^ 2) := (norm_pos_iff.mpr ht.1).trans_le (norm_le_radius t)
  have h3 : kernel t ≠ 0 := by
    unfold kernel
    positivity
  exact mul_ne_zero h3 ht.2

/-- The potential tends to zero along the ray. -/
theorem tendsto_potential_ray (hv : HasCompactSupport (⇑v)) (h0 : ∀ x, 0 ≤ v x) {ρ : ℝ}
    (hρ : ∀ x, v x ≠ 0 → ‖x‖ ≤ ρ) : Tendsto (fun s => potential v (ray s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (4 * Real.pi)⁻¹ * (s - ρ)⁻¹ * ∫ x, v x) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-ρ) tendsto_id)).const_mul
      (4 * Real.pi)⁻¹).mul_const (∫ x, v x)
    simpa [← sub_eq_add_neg] using h
  refine squeeze_zero' (.of_forall fun s => integral_nonneg fun t =>
    mul_nonneg (kernel_nonneg t) (h0 _)) ?_ h1
  filter_upwards [eventually_gt_atTop (max ρ 0)] with s hs
  have hs1 : ρ < s := (le_max_left _ _).trans_lt hs
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
  have hi : Integrable (⇑v) := v.integrable
  have h2 := integral_sub_left_eq_self (⇑v) (volume : Measure (Point 2)) (ray s)
  rw [← h2, ← integral_const_mul]
  refine integral_mono (integrable_potential hv (ray s)) ((hi.comp_sub_left (ray s)).const_mul _)
    fun t => ?_
  change kernel t * v (ray s - t) ≤ (4 * Real.pi)⁻¹ * (s - ρ)⁻¹ * v (ray s - t)
  by_cases ht : v (ray s - t) = 0
  · rw [ht, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ((kernel_le t).trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (sub_pos.mpr hs1) ?_) (by positivity))) (h0 _)
    have h3 := norm_sub_norm_le (ray s) (ray s - t)
    rw [sub_sub_cancel, norm_ray, abs_of_pos hs0] at h3
    linarith [hρ _ ht]

/-- The second normal derivative of the potential does not vanish on a whole ray. -/
theorem exists_curved (hv : HasCompactSupport (⇑v)) (h0 : ∀ x, 0 ≤ v x) (h1 : v 0 ≠ 0) {ρ : ℝ}
    (hρ : ∀ x, v x ≠ 0 → ‖x‖ ≤ ρ) (s₀ : ℝ) :
    ∃ s, s₀ ≤ s ∧ potential (axisDerivative 0 (axisDerivative 0 v)) (ray s) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hv' := Joint.compact_axisDerivative 0 hv
  let f (s : ℝ) := potential v (ray s)
  let f' (s : ℝ) := potential (axisDerivative 0 v) (ray s)
  let a := max s₀ 1
  have ha : 1 ≤ a := le_max_right _ _
  have hconst {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ s, a ≤ s → HasDerivAt g 0 s) (s : ℝ)
      (hs : a ≤ s) : g s = g a :=
    constant_of_has_deriv_right_zero hc.continuousOn (fun x hx => (hg x hx.1).hasDerivWithinAt) s
      ⟨hs, le_rfl⟩
  have d1 (s : ℝ) : HasDerivAt f (f' s) s := hasDerivAt_potential_ray hv s
  have d2 (s : ℝ) := hasDerivAt_potential_ray hv' s
  have h2 (s : ℝ) (hs : a ≤ s) : f' s = f' a :=
    hconst (continuous_iff_continuousAt.mpr fun s => (d2 s).continuousAt)
      (fun s hs => by simpa only [hn s ((le_max_left _ _).trans hs)] using d2 s) s hs
  have h3 (s : ℝ) (hs : a ≤ s) : f s - s * f' a = f a - a * f' a := by
    refine hconst (g := fun s => f s - s * f' a) ((continuous_iff_continuousAt.mpr fun s =>
      (d1 s).continuousAt).sub (continuous_id.mul continuous_const)) (fun s hs => ?_) s hs
    refine ((d1 s).sub ((hasDerivAt_id s).mul_const (f' a))).congr_deriv ?_
    rw [h2 s hs, one_mul, sub_self]
  have hl : Tendsto f atTop (𝓝 0) := tendsto_potential_ray hv h0 hρ
  have h4 : f' a = 0 := by
    have h5 := (hl.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hl
    rw [sub_zero] at h5
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h5
    filter_upwards [eventually_ge_atTop a] with s hs
    have h6 := h3 s hs
    have h7 := h3 (s + 1) (by linarith)
    change f' a = f (s + 1) - f s
    linarith
  have h5 : f a = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
    filter_upwards [eventually_ge_atTop a] with s hs
    have h6 := h3 s hs
    rw [h4, mul_zero, mul_zero, sub_zero, sub_zero] at h6
    exact h6.symm
  refine (potential_pos hv h0 h1 (x := ray a) fun hr => ?_).ne' h5
  have h6 := norm_ray a
  rw [hr, norm_zero, abs_of_nonneg (by linarith)] at h6
  linarith

theorem potential_shift (F : RealTest) (z x : Point 2) :
    potential (shiftProbe z F) x = potential F (x - z) := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  change kernel t * F (x - t - z) = kernel t * F (x - z - t)
  rw [sub_right_comm]

/-- There are a current on the left side and an angle with a nonzero boundary value. -/
theorem exists_trace_ne : ∃ (u : Fin 3 → RealTest) (b : RealTest), Compact u ∧
    (∃ d < 0, ∀ i, IsBelow d (u i)) ∧ HasCompactSupport (⇑b) ∧ trace u b ≠ 0 := by
  let φ : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  let v : RealTest := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hvφ (x : Point 2) : v x = φ x := rfl
  have hv : HasCompactSupport (⇑v) := φ.hasCompactSupport
  have h0 (x : Point 2) : 0 ≤ v x := φ.nonneg
  have h1 : v 0 ≠ 0 := by
    rw [hvφ, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
    exact one_ne_zero
  have hρ (x : Point 2) (hx : v x ≠ 0) : ‖x‖ ≤ 2 := by
    by_contra hn
    refine hx (φ.zero_of_le_dist ?_)
    rw [dist_zero_right]
    exact (not_le.mp hn).le
  obtain ⟨s, hs, hne⟩ := exists_curved hv h0 h1 hρ 3
  let w := shiftProbe (-ray s) v
  let u : Fin 3 → RealTest := Pi.single 0 w
  have hw : HasCompactSupport (⇑w) := hv.comp_homeomorph (Homeomorph.subRight (-ray s))
  have hu : Compact u := fun i => by
    by_cases hi : i = 0
    · subst hi
      simp only [u, Pi.single_eq_same]
      exact hw
    · simp only [u, Pi.single_eq_of_ne hi]
      exact HasCompactSupport.zero
  have hl (i : Fin 3) : IsBelow (-1) (u i) := by
    intro y hy
    by_cases hi : i = 0
    · subst hi
      simp only [u, Pi.single_eq_same]
      by_contra hn
      have h2 := (norm_le_pi_norm (y - -ray s) 0).trans (hρ _ hn)
      have h3 : (y - -ray s) 0 = y 0 + s := by simp [ray]
      rw [h3, Real.norm_eq_abs] at h2
      linarith [le_abs_self (y 0 + s)]
    · simp only [u, Pi.single_eq_of_ne hi]
      rfl
  let n := normalSlope u
  have hn : ContDiff ℝ ∞ n := contDiff_normalSlope hu
  have hn0 : n 0 ≠ 0 := by
    let G := axisDerivative 0 w
    have hG := Joint.compact_axisDerivative 0 (Joint.compact_axisDerivative 0 hw)
    have h2 : axisDerivative 0 (oddPart u) = axisDerivative 0 G + mirrorTest (axisDerivative 0 G) := by
      rw [oddPart, div_single, map_sub, axisDerivative_mirrorTest, turnSign, ite_eq_left rfl,
        neg_one_smul, sub_neg_eq_add]
    have h3 : n 0 = 2 * potential (axisDerivative 0 (axisDerivative 0 v)) (ray s) := by
      change potential (axisDerivative 0 (oddPart u)) 0 = _
      rw [h2, potential_add hG (compact_mirrorTest hG), potential_mirrorTest, map_zero]
      simp only [w, OrderedPhase.Wick.axisDerivative_shiftProbe, potential_shift, sub_neg_eq_add,
        zero_add]
      ring
    rw [h3]
    exact mul_ne_zero two_ne_zero hne
  let b : RealTest := HasCompactSupport.toSchwartzMap (f := fun x => v x * n x) hv.mul_right
    ((v.smooth ⊤).mul hn)
  have hb : HasCompactSupport (⇑b) := hv.mul_right (f' := n)
  refine ⟨u, b, hu, ⟨-1, by norm_num, hl⟩, hb, ?_⟩
  let H (x : Point 2) : ℝ := v x * n x * n x
  have hH : Continuous H := (v.continuous.mul hn.continuous).mul hn.continuous
  have hHc : HasCompactSupport H := hv.mul_right.mul_right
  have hp : planePoint 0 0 = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact planePoint_zero 0 0
    · exact planePoint_succ 0 0 j
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hH.comp (continuous_planePoint.comp (continuous_const.prodMk continuous_id)))
    (compact_slice hHc 0) (fun x => ?_) (x := 0) ?_).ne'
  · change 0 ≤ v _ * n _ * n _
    rw [mul_assoc]
    exact mul_nonneg (h0 _) (mul_self_nonneg _)
  · change v (planePoint 0 0) * n (planePoint 0 0) * n (planePoint 0 0) ≠ 0
    rw [hp]
    exact mul_ne_zero (mul_ne_zero h1 hn0) hn0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
