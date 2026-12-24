module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Agent

/-! Reading a random array at representatives changes its local averages in every
finite order by a small amount at large scales, continuity/macro-potential.md
section on compactness.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Frozen (stretched)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' : ℕ → ℝ} {b B : ℝ}
  {c : LatticeBond → Ω → ℝ} {π : Ω → Site → Site}

/-- A higher moment from the first one. -/
theorem sum_integral_pow_le (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Moderate μ m (f i))
    {q : ℕ} (hq : 1 ≤ q) {A : ℝ} (hA : ∑ i ∈ s, ∫ ω, |f i ω| ∂μ ≤ A) :
    ∑ i ∈ s, ∫ ω, |f i ω| ^ q ∂μ ≤ √A * √(s.card * m (2 * q - 1)) := by
  have hs (i : ι) (hi : i ∈ s) : AEStronglyMeasurable (fun ω => √|f i ω|) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hf i hi).measurable.norm
  have e1 (i : ι) (ω : Ω) : √|f i ω| ^ 2 = |f i ω| := Real.sq_sqrt (abs_nonneg _)
  have e2 (i : ι) (ω : Ω) : (|f i ω| ^ (q - 1) * √|f i ω|) ^ 2 = |f i ω| ^ (2 * q - 1) := by
    rw [mul_pow, e1, ← pow_mul, ← pow_succ]
    congr 1
    omega
  have hm (i : ι) (hi : i ∈ s) :
      AEStronglyMeasurable (fun ω => |f i ω| ^ (q - 1) * √|f i ω|) μ :=
    ((hf i hi).measurable.norm.pow (q - 1)).mul (hs i hi)
  have h := sum_integral_mul_le s (f := fun i ω => √|f i ω|)
    (g := fun i ω => |f i ω| ^ (q - 1) * √|f i ω|) (B := s.card * m (2 * q - 1))
    (fun i hi => (memLp_two_iff_integrable_sq (hs i hi)).mpr
      (by simpa only [e1, pow_one] using (hf i hi).integrable 1))
    (fun i hi => (memLp_two_iff_integrable_sq (hm i hi)).mpr
      (by simpa only [e2] using (hf i hi).integrable _))
    (by simpa only [e1] using hA) (by
      simp only [e2]
      exact (Finset.sum_le_card_nsmul s _ _ fun i hi => (hf i hi).le _).trans_eq
        (nsmul_eq_mul _ _))
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun ω => ?_)) h
  change |f i ω| ^ q = |√|f i ω| * (|f i ω| ^ (q - 1) * √|f i ω|)|
  have h0 : 0 ≤ √|f i ω| * (|f i ω| ^ (q - 1) * √|f i ω|) := by positivity
  rw [abs_of_nonneg h0, show √|f i ω| * (|f i ω| ^ (q - 1) * √|f i ω|) =
    |f i ω| ^ (q - 1) * √|f i ω| ^ 2 by ring, e1, ← pow_succ]
  congr 1
  omega

/-- The bounds for the moments of the difference between the two readings. -/
def gap (b B : ℝ) (m : ℕ → ℝ) (q : ℕ) : ℝ := 2 ^ q * (moved b B m q + m q)

theorem Nearby.moderate_sub [IsProbabilityMeasure μ] (h : Nearby μ b B π) {U : Site → Ω → ℝ}
    (hU : ∀ x, Moderate μ m (U x)) (x : Site) :
    Moderate μ (gap b B m) fun ω => U (π ω x) ω - U x ω := (h.moderate hU x).sub (hU x)

theorem Nearby.measurable_far (h : Nearby μ b B π) (x : Site) (l : ℕ) :
    MeasurableSet {ω | (l:ℝ) ≤ dist (π ω x) x} := by
  have hm : Measurable fun ω => π ω x := measurable_to_countable' fun y => h.measurable x y
  exact hm (Set.to_countable {y : Site | (l:ℝ) ≤ dist y x}).measurableSet

theorem exists_near_small [IsProbabilityMeasure μ] (hc : Elliptic μ m' c) (hπ : Nearby μ b B π)
    (m : ℕ → ℝ) (C a : ℝ) (ha : 0 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ U : Site → Ω → ℝ, Rough μ m C R U c → ∀ Q : Finset Site,
      (Q.card : ℝ) ≤ a * R ^ 3 →
        ∑ x ∈ Q, ∫ ω, |U (π ω x) ω - U x ω| ∂μ ≤ η * R ^ 3 := by
  have hlim : Tendsto (fun l : ℕ => a * (√(B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))) *
      √(gap b B m 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => (l:ℝ) ^ (1/4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hπ.rate)).const_mul B
    have h3 := (((Real.continuous_sqrt.tendsto _).comp h2).mul_const √(gap b B m 2)).const_mul a
    simpa using h3
  obtain ⟨l, hl⟩ := (hlim.eventually_le_const (half_pos hη)).exists
  let δ := η / (2 * ((box l).card + 1))
  have hδ : 0 < δ := by positivity
  have hk : ∀ᶠ R : ℕ in atTop, ∀ k ∈ box l, ∀ U : Site → Ω → ℝ, Rough μ m C R U c →
      ∀ Q : Finset Site, (Q.card : ℝ) ≤ a * R ^ 3 →
        ∑ x ∈ Q, ∫ ω, |U (x + k) ω - U x ω| ∂μ ≤ δ * R ^ 3 :=
    (Filter.eventually_all_finset _).mpr fun k _ => exists_shift_small hc m C a ha k hδ
  filter_upwards [hk] with R hR U hU Q hQ
  let A (x : Site) : Set Ω := {ω | (l:ℝ) ≤ dist (π ω x) x}
  have hd (x : Site) := hπ.moderate_sub hU.field x
  have hi (x k : Site) : Integrable (fun ω => |U (x + k) ω - U x ω|) μ :=
    ((hU.field _).sub (hU.field _)).integrable_one.abs
  have hj (x : Site) : Integrable ((A x).indicator fun ω => |U (π ω x) ω - U x ω|) μ :=
    (hd x).integrable_one.abs.indicator (hπ.measurable_far x l)
  have key (x : Site) : ∫ ω, |U (π ω x) ω - U x ω| ∂μ ≤
      ∑ k ∈ box l, ∫ ω, |U (x + k) ω - U x ω| ∂μ +
        √(B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))) * √(gap b B m 2) := by
    refine le_trans ?_ (add_le_add le_rfl (integral_indicator_le (hd x)
      (hπ.measurable_far x l).nullMeasurableSet (hπ.tail x l)))
    rw [← integral_finsetSum _ fun k _ => hi x k,
      ← integral_add (integrable_finsetSum _ fun k _ => hi x k) (hj x)]
    refine integral_mono (hd x).integrable_one.abs
      ((integrable_finsetSum _ fun k _ => hi x k).add (hj x)) fun ω => ?_
    change |U (π ω x) ω - U x ω| ≤ ∑ k ∈ box l, |U (x + k) ω - U x ω| + _
    by_cases hω : ω ∈ A x
    · rw [Set.indicator_of_mem hω]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hmem : π ω x - x ∈ box l := by
        refine (Pressure.box_mem_iff _ _).mpr fun i => ?_
        have h1 : dist (π ω x i) (x i) ≤ l := (dist_le_pi_dist (π ω x) x i).trans (not_le.mp hω).le
        rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at h1
        exact abs_le.mp (by exact_mod_cast h1)
      have h2 := Finset.single_le_sum (f := fun k => |U (x + k) ω - U x ω|)
        (fun _ _ => abs_nonneg _) hmem
      simpa only [add_sub_cancel x (π ω x)] using h2
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ k ∈ box l, ∑ x ∈ Q, ∫ ω, |U (x + k) ω - U x ω| ∂μ ≤ η / 2 * R ^ 3 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => hR k hk U hU Q hQ).trans ?_
    rw [nsmul_eq_mul]
    calc ((box l).card : ℝ) * (δ * R ^ 3) ≤ ((box l).card + 1) * (δ * R ^ 3) := by
          gcongr
          linarith
      _ = _ := by
        change _ * (η / (2 * _) * _) = _
        field_simp
  have h2 : (Q.card : ℝ) * (√(B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))) * √(gap b B m 2)) ≤
      η / 2 * R ^ 3 := by
    refine (mul_le_mul_of_nonneg_right hQ (by positivity)).trans ?_
    calc a * R ^ 3 * (√(B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))) * √(gap b B m 2)) =
        a * (√(B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))) * √(gap b B m 2)) * R ^ 3 := by ring
      _ ≤ _ := by gcongr
  linarith

/-- The same statement in every finite order. -/
theorem exists_near_power [IsProbabilityMeasure μ] (hc : Elliptic μ m' c) (hπ : Nearby μ b B π)
    (m : ℕ → ℝ) (C a : ℝ) (ha : 0 ≤ a) {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ U : Site → Ω → ℝ, Rough μ m C R U c → ∀ Q : Finset Site,
      (Q.card : ℝ) ≤ a * R ^ 3 →
        ∑ x ∈ Q, ∫ ω, |U (π ω x) ω - U x ω| ^ q ∂μ ≤ η * R ^ 3 := by
  let T := a * |gap b B m (2 * q - 1)| + 1
  have hT : 0 < T := by positivity
  filter_upwards [exists_near_small hc hπ m C a ha (div_pos (pow_pos hη 2) hT)] with R hR U hU Q hQ
  refine (sum_integral_pow_le Q (fun x _ => hπ.moderate_sub hU.field x) hq (hR U hU Q hQ)).trans ?_
  refine sqrt_mul_sqrt_le (by positivity) (by positivity) ?_
  have hg := (hπ.moderate_sub hU.field 0).nonneg (2 * q - 1)
  have h1 : (Q.card : ℝ) * gap b B m (2 * q - 1) ≤ T * R ^ 3 := by
    calc (Q.card : ℝ) * gap b B m (2 * q - 1) ≤ a * R ^ 3 * |gap b B m (2 * q - 1)| :=
          mul_le_mul hQ (le_abs_self _) hg (by positivity)
      _ = a * |gap b B m (2 * q - 1)| * R ^ 3 := by ring
      _ ≤ _ := by
        gcongr
        exact (lt_add_one _).le
  calc η ^ 2 / T * R ^ 3 * (Q.card * gap b B m (2 * q - 1)) ≤ η ^ 2 / T * R ^ 3 * (T * R ^ 3) := by
        gcongr
    _ = _ := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
