module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Cap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reading the flux through one sphere

A current is continuous near a sphere. Suppose that every narrow radial
cap around the sphere has the same integral against it. Then this
integral is the negative outward flux through the sphere, in the
convention of radial projection from the ball.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation MeasureTheory Filter
open OrderedPhase.Newton (Space Sphere angular ballIntegral)
open Current.Insertion (radialPart capSlope)
open Stress.Geometry
open scoped Topology ContDiff

variable {J : Fin 3 → Point 2 → ℝ} {c : Point 2} {r w m : ℝ}

theorem flat : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding

theorem flat_radius (q : Space) : radius q.ofLp = ‖q‖ := by
  simp [radius, EuclideanSpace.norm_eq]

/-- A closed spherical shell. -/
def shellSet (c : Point 2) (r w : ℝ) : Set (Point 2) := {p | |radius (p - c) - r| ≤ w}

theorem shellSet_compact (c : Point 2) (r w : ℝ) : IsCompact (shellSet c r w) := by
  have hc : Continuous fun p : Point 2 => |radius (p - c) - r| :=
    ((continuous_radius.comp (continuous_id.sub continuous_const)).sub continuous_const).abs
  refine (isCompact_closedBall c (r + w)).of_isClosed_subset
    (isClosed_le hc continuous_const) fun p hp => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h := (abs_le.mp (show |radius (p - c) - r| ≤ w from hp)).2
  exact (Current.Insertion.radius_ge _).trans (by linarith only [h])

/-- A radial cap profile falling from one to zero across the sphere. -/
structure IsCap (r w : ℝ) (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  antitone : Antitone θ
  inner : ∀ t, t ≤ (r - w) ^ 2 → θ t = 1
  outer : ∀ t, (r + w) ^ 2 ≤ t → θ t = 0

theorem exists_cap (hr : 0 < r) (hw : 0 < w) : ∃ θ, IsCap r w θ := by
  have hd : 0 < (r + w) ^ 2 - (r - w) ^ 2 := by nlinarith [mul_pos hr hw]
  refine ⟨fun t => Real.smoothTransition (((r + w) ^ 2 - t) / ((r + w) ^ 2 - (r - w) ^ 2)),
    ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  · intro s t hst
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

theorem deriv_flat {θ : ℝ → ℝ} {a : ℝ} {O : Set ℝ} (hO : IsOpen O)
    (h : ∀ t ∈ O, θ t = a) {t : ℝ} (ht : t ∈ O) : deriv θ t = 0 := by
  have he : θ =ᶠ[𝓝 t] fun _ => a := by
    filter_upwards [hO.mem_nhds ht] with s hs using h s hs
  rw [he.deriv_eq, deriv_const]

theorem IsCap.deriv_zero {θ : ℝ → ℝ} (hθ : IsCap r w θ) {s : ℝ} (hw₀ : 0 ≤ w)
    (hw : w < r) (hs : 0 < s)
    (h : w < |s - r|) : deriv θ (s ^ 2) = 0 := by
  rcases lt_abs.mp h with h | h
  · refine deriv_flat isOpen_Ioi (fun t ht => hθ.outer t (le_of_lt ht))
      (show (r + w) ^ 2 < s ^ 2 from pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  · exact deriv_flat isOpen_Iio (fun t ht => hθ.inner t (le_of_lt ht))
      (show s ^ 2 < (r - w) ^ 2 from pow_lt_pow_left₀ (by linarith) hs.le two_ne_zero)

/-- Clamp the radial variable to the shell. -/
def clamp (r w s : ℝ) : ℝ := max (r - w) (min s (r + w))

theorem clamp_mem (hw : 0 ≤ w) (s : ℝ) : |clamp r w s - r| ≤ w := by
  have h₁ : r - w ≤ clamp r w s := le_max_left _ _
  have h₂ : clamp r w s ≤ r + w := max_le (by linarith) (min_le_right _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clamp_eq {s : ℝ} (h : |s - r| ≤ w) : clamp r w s = s := by
  have h' := abs_le.mp h
  rw [clamp, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The radius times the angular integral of the contracted current. On
the shell this is the outward flux. -/
def shellFlux (J : Fin 3 → Point 2 → ℝ) (c : Point 2) (r w s : ℝ) : ℝ :=
  clamp r w s * angular (radialPart J c) (clamp r w s)

theorem radius_ray (v : Sphere) {t : ℝ} (ht : 0 < t) :
    radius (t • (v : Space)).ofLp = t := by
  rw [flat_radius, norm_smul, OrderedPhase.Newton.norm_coe, mul_one, Real.norm_of_nonneg ht.le]

theorem shellFlux_continuous (hw : 0 ≤ w) (hw' : w < r)
    (hJ : ∀ i, ContinuousOn (J i) (shellSet c r w)) : Continuous (shellFlux J c r w) := by
  have hc : Continuous (clamp r w) := by unfold clamp; fun_prop
  have hp (s : ℝ) : 0 < clamp r w s := (sub_pos.mpr hw').trans_le (le_max_left _ _)
  have hj : Continuous (fun z : ℝ × Sphere => radialPart J c (clamp r w z.1 • (z.2 : Space))) := by
    have hv : Continuous fun z : ℝ × Sphere => clamp r w z.1 • (z.2 : Space) :=
      (hc.comp continuous_fst).smul (continuous_subtypeVal.comp continuous_snd)
    have hv' : Continuous fun z : ℝ × Sphere => (clamp r w z.1 • (z.2 : Space)).ofLp :=
      (PiLp.continuous_ofLp 2 _).comp hv
    refine continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv').mul ?_
    refine (hJ i).comp_continuous (continuous_const.add hv') fun z => ?_
    change |radius (c + (clamp r w z.1 • (z.2 : Space)).ofLp - c) - r| ≤ w
    rw [add_sub_cancel_left, radius_ray _ (hp _)]
    exact clamp_mem hw _
  refine hc.mul ?_
  unfold angular
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Space).toSphere) hj isCompact_univ

/-- Polar form of a cap integral. -/
theorem cap_polar {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ w) (hw' : w < r)
    (hJ : ∀ i, ContinuousOn (J i) (shellSet c r w)) {θ : ℝ → ℝ} (hθ : IsCap r v θ) :
    (∫ p, ∑ i, capSlope θ i (p - c) * J i p) =
      ∫ s in Set.Ioi (0 : ℝ), deriv (fun s => θ (s ^ 2)) s * shellFlux J c r w s := by
  let F : Point 2 → ℝ := fun p => ∑ i, capSlope θ i (p - c) * J i p
  have hs1 : ContDiff ℝ 1 θ := hθ.smooth.of_le (by simp)
  have hF : Integrable F := by
    have hc : ContinuousOn F (shellSet c r w) := continuousOn_finsetSum _ fun i _ =>
      ((Current.Insertion.capSlope_continuous hs1 i).comp
        (continuous_id.sub continuous_const)).continuousOn.mul (hJ i)
    refine (hc.integrableOn_compact (shellSet_compact c r w)).integrable_of_forall_notMem_eq_zero
      fun p hp => ?_
    have h : w < |radius (p - c) - r| := not_le.mp hp
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (show 0 ≤ radius (p - c) from Real.sqrt_nonneg _).eq_or_lt with h₀ | h₀
    · have hz : p - c = 0 := by
        by_contra hn
        exact (radius_pos hn).ne h₀
      rw [capSlope, hz]
      simp
    · rw [capSlope, hθ.deriv_zero hv (hv'.trans_lt hw') h₀ (hv'.trans_lt h), zero_mul, zero_mul]
  let U : Space → ℝ := fun q => F (c + q.ofLp)
  have hm := PiLp.volume_preserving_ofLp (Fin 3)
  have hU : Integrable U :=
    (hm.integrable_comp_emb flat (g := fun y => F (c + y))).mpr (hF.comp_add_left c)
  have hs : (∫ p, F p) = ∫ q, U q := by
    rw [← integral_add_left_eq_self F c]
    exact (hm.integral_comp flat fun y => F (c + y)).symm
  change (∫ p, F p) = _
  rw [hs, OrderedPhase.Newton.integral_polar U hU]
  refine setIntegral_congr_fun measurableSet_Ioi fun s h₀ => ?_
  have h₀' : 0 < s := h₀
  have hd : deriv (fun s => θ (s ^ 2)) s = deriv θ (s ^ 2) * (2 * s) := by
    have h := (hs1.differentiable one_ne_zero (s ^ 2)).hasDerivAt.comp s (hasDerivAt_pow 2 s)
    refine (HasDerivAt.congr_deriv (f := fun s => θ (s ^ 2)) h ?_).deriv
    norm_num
  have he : angular U s = 2 * deriv θ (s ^ 2) * angular (radialPart J c) s := by
    rw [angular, angular, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    change (∑ i, capSlope θ i (c + (s • (v : Space)).ofLp - c) *
      J i (c + (s • (v : Space)).ofLp)) = 2 * deriv θ (s ^ 2) *
        ∑ i, (s • (v : Space)).ofLp i * J i (c + (s • (v : Space)).ofLp)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel_left, capSlope, radius_ray v h₀']
    ring
  rw [he, hd]
  by_cases h : |s - r| ≤ v
  · rw [shellFlux, clamp_eq (h.trans hv')]
    ring
  · rw [hθ.deriv_zero hv (hv'.trans_lt hw') h₀' (not_le.mp h)]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
