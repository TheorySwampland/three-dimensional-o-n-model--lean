module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Envelope
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The value of the Hopf–Lax envelope along a noisy displacement segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport
open scoped NNReal

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]
variable {K : Set (ι → ℝ)} {φ : (ι → ℝ) → ℝ} {H : ℝ≥0}

/-- The expected supporting potential at the current interpolation time. -/
def pathValue (π : Measure P) (K : Set E) (c : ℝ → ℝ) (φ : E → ℝ) (σ s : ℝ) : ℝ :=
  ∫ u, envelope K c φ s (read (point s) σ u) ∂π.prod (noise ι)

omit [Fintype ι] in
theorem read_sub_read_point (s t σ : ℝ) (u : P × E) :
    read (point s) σ u - read (point t) σ u = (t - s) • displacement u.1 := by
  ext i
  simp only [read, point, displacement, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem centered_shift (π : Measure P) (s t σ : ℝ) (u : P × E) :
    read (point s) σ u + (t - s) • centered π s σ u =
      read (point t) σ u + (t - s) • drift π s σ (read (point s) σ u) := by
  rw [centered, smul_sub, ← read_sub_read_point s t σ u]
  abel

theorem integrable_path (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : LipschitzWith H φ) (hi : Integrable id π) (s σ : ℝ) :
    Integrable (fun u => envelope K c φ s (read (point s) σ u)) (π.prod (noise ι)) :=
  integrable_lipschitz_comp (envelope_lipschitz hK hne hc hφ s)
    (integrable_read (integrable_point hi s) σ)

theorem path_sub_le (hK : IsCompact K) (hc : Continuous c) (hφ : LipschitzWith H φ)
    (hi : Integrable id π) (hπ : ∀ᵐ u ∂π, displacement u ∈ K)
    {R M : ℝ} (hR : ∀ v ∈ K, ‖v‖ ≤ R) (hM : ∀ v ∈ K, ‖tableCost c v‖ ≤ M) (s t σ : ℝ) :
    pathValue π K c φ σ s - pathValue π K c φ σ t ≤
      (H * R + (H * R + M)) * dist s t := by
  obtain ⟨v, hv⟩ := hπ.exists
  have hn : K.Nonempty := ⟨_, hv⟩
  have hI := integrable_path hK hn hc hφ hi
  let B : ℝ := (H * R + (H * R + M)) * dist s t
  rw [pathValue, pathValue, ← integral_sub (hI _ _) (hI _ _)]
  have he : (∫ _u, B ∂π.prod (noise ι)) = B := by simp
  refine le_trans (integral_mono_ae ((hI s σ).sub (hI t σ)) (integrable_const B) ?_) he.le
  filter_upwards [(measurePreserving_fst (ν := noise ι)).quasiMeasurePreserving.ae hπ]
    with u hu
  have h := (envelope_lipschitz hK hn hc hφ s).dist_le_mul
    (read (point s) σ u) (read (point t) σ u)
  rw [Real.dist_eq, dist_eq_norm, read_sub_read_point, norm_smul, ← dist_eq_norm,
    dist_comm t s, mul_comm (dist s t), ← mul_assoc] at h
  have hh := (abs_le.mp h).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR _ hu) H.coe_nonneg)
      dist_nonneg)
  have ht := envelope_time hK hn hc hφ hR hM (read (point t) σ u) s t
  change envelope K c φ s (read (point s) σ u) - envelope K c φ t (read (point t) σ u) ≤ B
  unfold B
  linarith only [hh, ht]

theorem continuous_path (hK : IsCompact K) (hc : Continuous c) (hφ : LipschitzWith H φ)
    (hi : Integrable id π) (hπ : ∀ᵐ u ∂π, displacement u ∈ K) (σ : ℝ) :
    Continuous (pathValue π K c φ σ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_tableCost hc).continuousOn
  let B : ℝ := H * R + (H * R + M)
  suffices LipschitzWith B.toNNReal (pathValue π K c φ σ) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) dist_nonneg)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨path_sub_le hK hc hφ hi hπ hR hM s t σ, by
    rw [dist_comm]
    exact path_sub_le hK hc hφ hi hπ hR hM t s σ⟩

theorem path_shift_le (hK : IsCompact K) (hk : Convex ℝ K) (hc : RegularCost c L)
    (hφ : LipschitzWith H φ) (hi : Integrable id π)
    (hπ : ∀ᵐ u ∂π, displacement u ∈ K) (hσ : 0 < σ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (∫ u, envelope K c φ s (read (point s) σ u + (t - s) • centered π s σ u)
      ∂π.prod (noise ι)) -
      (t - s) * (∫ u, tableCost c (drift π s σ (read (point s) σ u)) ∂π.prod (noise ι)) ≤
        pathValue π K c φ σ t := by
  obtain ⟨v, hv⟩ := hπ.exists
  have hn : K.Nonempty := ⟨_, hv⟩
  have hI := integrable_read (integrable_point hi s) σ
  have hJ := (integrable_centered hi hσ s).smul (t - s)
  have hE := envelope_lipschitz hK hn hc.contDiff.continuous hφ s
  have h1 := integrable_lipschitz_comp hE (hI.add hJ)
  have h2 := (integrable_drift_cost hc hi hσ s).comp_measurable
    (measurable_read (continuous_point s).measurable σ)
  erw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _)]
  refine integral_mono (h1.sub (h2.const_mul _))
    (integrable_path hK hn hc.contDiff.continuous hφ hi t σ) ?_
  intro u
  change envelope K c φ s (read (point s) σ u + (t - s) • centered π s σ u) -
    (t - s) * tableCost c (drift π s σ (read (point s) σ u)) ≤ _
  rw [centered_shift]
  exact envelope_step hK hk hc.contDiff.continuous hc.convex hφ.continuous hs hst _
    (drift_mem hi hσ s _ hk hK.isClosed hπ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
