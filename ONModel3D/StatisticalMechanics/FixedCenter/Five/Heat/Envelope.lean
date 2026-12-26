module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Cost
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Hopf–Lax envelope for the displacement cost. It suffices to optimize over a
compact convex set of velocities containing all displacements. In particular the
envelope is Lipschitz in space and time, including at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Transport

open scoped NNReal

variable {ι : Type} [Fintype ι] {c : ℝ → ℝ} {K : Set (ι → ℝ)} {L : ℝ≥0}
    {φ ψ : (ι → ℝ) → ℝ}
local notation "E" => (ι → ℝ)

/-- Maximize the value at the starting point less the cost of a constant velocity. -/
def envelope (K : Set E) (c : ℝ → ℝ) (φ : E → ℝ) (s : ℝ) (z : E) : ℝ :=
  sSup ((fun v => φ (z + s • v) - s * tableCost c v) '' K)

theorem continuous_tableCost (hc : Continuous c) : Continuous (tableCost (ι := ι) c) := by
  unfold tableCost
  fun_prop

theorem envelope_attained (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : Continuous φ) (s : ℝ) (z : E) :
    ∃ v ∈ K, envelope K c φ s z = φ (z + s • v) - s * tableCost c v := by
  refine hK.exists_sSup_image_eq hne ?_
  have := continuous_tableCost (ι := ι) hc
  fun_prop

theorem le_envelope (hK : IsCompact K) (hc : Continuous c) (hφ : Continuous φ)
    (s : ℝ) (z : E) {v : E} (hv : v ∈ K) :
    φ (z + s • v) - s * tableCost c v ≤ envelope K c φ s z := by
  refine le_csSup (hK.bddAbove_image ?_) (mem_image_of_mem _ hv)
  have := continuous_tableCost (ι := ι) hc
  fun_prop

theorem envelope_zero (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : Continuous φ) (z : E) : envelope K c φ 0 z = φ z := by
  obtain ⟨v, _, he⟩ := envelope_attained hK hne hc hφ 0 z
  simpa only [zero_smul, add_zero, zero_mul, sub_zero] using he

theorem envelope_one (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : Continuous φ) (hle : ∀ x y, φ x + ψ y ≤ cost c (x, y)) (z : E) :
    envelope K c φ 1 z ≤ -ψ z := by
  obtain ⟨v, _, he⟩ := envelope_attained hK hne hc hφ 1 z
  rw [he, one_smul, one_mul]
  have h := hle (z + v) z
  rw [← tableCost_sub, add_sub_cancel_left] at h
  linarith

/-- Append a segment with velocity `v` to any admissible segment. -/
theorem envelope_step (hK : IsCompact K) (hk : Convex ℝ K) (hc : Continuous c)
    (hc' : ConvexOn ℝ univ c) (hφ : Continuous φ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (z : E) {v : E} (hv : v ∈ K) :
    envelope K c φ s (z + (t - s) • v) - (t - s) * tableCost c v ≤
      envelope K c φ t z := by
  obtain ⟨w, hw, he⟩ := envelope_attained hK ⟨v, hv⟩ hc hφ s (z + (t - s) • v)
  have ht := hs.trans_le hst
  have ha := div_nonneg (sub_nonneg.mpr hst) ht.le
  have hb := div_nonneg hs.le ht.le
  have hab : (t - s) / t + s / t = 1 := by
    rw [← add_div, sub_add_cancel, div_self ht.ne']
  have hu := hk hv hw ha hb hab
  have hu' := le_envelope hK hc hφ t z hu
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne',
    mul_div_cancel₀ _ ht.ne', ← add_assoc] at hu'
  have hcost := mul_le_mul_of_nonneg_left ((convex_tableCost hc').2
    (mem_univ v) (mem_univ w) ha hb hab) ht.le
  rw [smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht.ne',
    ← mul_assoc t, mul_div_cancel₀ _ ht.ne'] at hcost
  rw [he]
  linarith only [hcost, hu']

theorem envelope_lipschitz (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : LipschitzWith L φ) (s : ℝ) : LipschitzWith L (envelope K c φ s) := by
  have aux (z w : E) : envelope K c φ s z - envelope K c φ s w ≤ L * dist z w := by
    obtain ⟨v, hv, he⟩ := envelope_attained hK hne hc hφ.continuous s z
    have h := hφ.dist_le_mul (z + s • v) (w + s • v)
    rw [Real.dist_eq, dist_add_right] at h
    linarith only [(abs_le.mp h).2, he, le_envelope hK hc hφ.continuous s w hv]
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux z w, by rw [dist_comm]; exact aux w z⟩

theorem envelope_time (hK : IsCompact K) (hne : K.Nonempty) (hc : Continuous c)
    (hφ : LipschitzWith L φ) {R M : ℝ} (hR : ∀ v ∈ K, ‖v‖ ≤ R)
    (hM : ∀ v ∈ K, ‖tableCost c v‖ ≤ M) (z : E) (s t : ℝ) :
    envelope K c φ s z - envelope K c φ t z ≤ (L * R + M) * dist s t := by
  obtain ⟨v, hv, he⟩ := envelope_attained hK hne hc hφ.continuous s z
  have h := hφ.dist_le_mul (z + s • v) (z + t • v)
  rw [Real.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm,
    mul_comm (dist s t), ← mul_assoc] at h
  have h1 := (abs_le.mp h).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR v hv) L.coe_nonneg)
      dist_nonneg)
  have h2 : (t - s) * tableCost c v ≤ M * dist s t := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm, mul_comm, Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (hM v hv) (abs_nonneg _)
  linarith only [h1, h2, he, le_envelope hK hc hφ.continuous t z hv]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
