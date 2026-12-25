module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Shortfall
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Reflected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Result

/-! The normalized three-point function is close to `2 α / (|u| |v|)` in the mean over the pairs
of points of a band around the double label. The function is bounded there, also at pairs of
points close to each other. This is reconnect/backward.md (6) with both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Metric Set
open Tensor (corner point)
open Threshold (BoundaryState)
open Growth (triple)
open Ratio (relative relative_pos Steady)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Chain (mean Positive Null Expansion Regular coefficient)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem axial_back (ha : Ratio.Far.Amplitude i j ν) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, axial i j ν (2 ^ (n - l)) ≤ 4 * 2 ^ l * axial i j ν (2 ^ n) := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((ha.eventually (lt_mem_nhds (half_lt_self hA))).and
    (ha.eventually (gt_mem_nhds (by linarith : A < 2 * A))))
  filter_upwards [eventually_ge_atTop (R₀ + l)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show l ≤ n by omega)
  rw [Nat.add_sub_cancel]
  have h1 := (hR₀ (2 ^ m) ((show R₀ ≤ m by omega).trans Nat.lt_two_pow_self.le)).2
  have h2 := (hR₀ (2 ^ (m + l)) ((show R₀ ≤ m + l by omega).trans Nat.lt_two_pow_self.le)).1
  push_cast at h1 h2
  rw [pow_add] at h2
  have hm : (0:ℝ) < 2 ^ m := by positivity
  refine le_of_mul_le_mul_left ?_ hm
  linarith

theorem relative_back (h : BoundaryState β ν) (hij : i ≠ j) (hu : Steady i j ν) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, relative i j ν (n - l) ≤ 2 * relative i j ν n := by
  have hpos := relative_pos h hij
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((Ratio.near_tendsto hpos hu l).eventually (lt_mem_nhds (by norm_num : (1:ℝ) / 2 < 1)))
  filter_upwards [eventually_ge_atTop (n₀ + l)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show l ≤ n by omega)
  rw [Nat.add_sub_cancel]
  have := (div_lt_div_iff₀ two_pos (hpos m)).mp (hn₀ m (by omega))
  linarith

theorem double_unit (h : BoundaryState β ν) (hij : i ≠ j) (n : ℕ) :
    double i j ν (2 ^ n) = √2 * relative i j ν n * axial i j ν (2 ^ n) := by
  have h1 := mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij (2 ^ n))
  rw [mul_right_comm, mul_comm, relative, div_mul_cancel₀ _ h1.ne']

theorem double_back (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hu : Steady i j ν) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, double i j ν (2 ^ (n - l)) ≤ 8 * 2 ^ l * double i j ν (2 ^ n) := by
  filter_upwards [axial_back ha l, relative_back h hij hu l] with n h1 h2
  have h3 := (relative_pos h hij n).le
  have h4 := (Growth.axial_pos h hij (2 ^ (n - l))).le
  rw [double_unit h hij, double_unit h hij]
  calc _ ≤ √2 * (2 * relative i j ν n) * (4 * 2 ^ l * axial i j ν (2 ^ n)) := by gcongr
    _ = _ := by ring

/-- The normalized three-point function is bounded away from its double label. -/
theorem mean_bounded (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hu : Steady i j ν) (k : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ u v : Site,
      2 ^ n ≤ 2 ^ k * radius u → 2 ^ n ≤ 2 ^ k * radius v →
        mean i j ν (2 ^ n) [.site true u, .site true v, .pole false 0] ≤ K := by
  obtain ⟨C, hC⟩ := (Product.reflected hij h).chain 64
  refine ⟨(max C 1) * (8 * 2 ^ (k + 6)) * (4 * 2 ^ k), by positivity, ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (axial_back ha 4)
  filter_upwards [eventually_ge_atTop (n₀ + k + 6), axial_back ha k,
    double_back h hij ha hu (k + 6)] with n hn h1 h2 u v h3 h4
  have hr : 2 ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hle {x : Site} (hx : 2 ^ n ≤ 2 ^ k * radius x) : 2 ^ (n - k) ≤ radius x := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
    rwa [mul_comm (2 ^ k) (2 ^ (n - k)), hr]
  have h5 := hC (2 ^ (n - k)) ((by norm_num : 64 = 2 ^ 6).le.trans
    (Nat.pow_le_pow_right two_pos (by omega))) (by
      have h6 := hn₀ (n - k) (by omega)
      rw [show 2 ^ (n - k) / 16 = 2 ^ (n - k - 4) by
        rw [show 16 = 2 ^ 4 by norm_num, Nat.pow_div (by omega) two_pos]]
      exact h6.trans (le_of_eq (by norm_num))) 0 u v (by simpa using hle h3) (by simpa using hle h4)
  rw [sub_zero, sub_zero, show 2 ^ (n - k) / 64 = 2 ^ (n - (k + 6)) by
    rw [show 64 = 2 ^ 6 by norm_num, Nat.pow_div (by omega) two_pos]; congr 1] at h5
  have hg := Growth.axial_pos h hij (2 ^ n)
  have hd := Growth.double_pos h hij (2 ^ n)
  have hroot : √(axial i j ν (radius u) * axial i j ν (radius v)) ≤ 4 * 2 ^ k * axial i j ν (2 ^ n) := by
    refine Real.sqrt_le_sqrt (mul_le_mul ((Growth.axial_anti h hij (hle h3)).trans h1)
      ((Growth.axial_anti h hij (hle h4)).trans h1) (Growth.axial_pos h hij _).le
      (by positivity)) |>.trans (le_of_eq (Real.sqrt_mul_self (by positivity)))
  rw [Chain.mean_triple h hij, div_le_iff₀ (mul_pos hd hg)]
  refine h5.trans ?_
  calc _ ≤ max C 1 * (8 * 2 ^ (k + 6) * double i j ν (2 ^ n)) *
        (4 * 2 ^ k * axial i j ν (2 ^ n)) := by
        refine mul_le_mul (mul_le_mul (le_max_left _ _) h2 (Growth.double_pos h hij _).le
          (by positivity)) hroot (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- The sites whose distance from the origin is comparable with `2 ^ n`. -/
def band (k n : ℕ) : Finset Site := (box (2 ^ k * 2 ^ n)).filter fun x => 2 ^ n ≤ 2 ^ k * radius x

theorem mem_band {k n : ℕ} {x : Site} :
    x ∈ band k n ↔ radius x ≤ 2 ^ k * 2 ^ n ∧ 2 ^ n ≤ 2 ^ k * radius x := by
  rw [band, Finset.mem_filter, radius_le]

/-- The distance of the normalized three-point function from its limiting shape. -/
def gap (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) (u v : Site) : ℝ :=
  |mean i j ν (2 ^ n) [.site true u, .site true v, .pole false 0] -
    2 * coefficient i j ν (2 ^ n) * (‖point (2 ^ n) u‖⁻¹ * ‖point (2 ^ n) v‖⁻¹)|

theorem band_norm {k n : ℕ} {x : Site} (hx : x ∈ band k n) :
    ((2:ℝ) ^ k)⁻¹ ≤ ‖point (2 ^ n) x‖ ∧ ‖point (2 ^ n) x‖ ≤ 2 * 2 ^ k := by
  obtain ⟨h1, h2⟩ := mem_band.mp hx
  have hn : 0 < 2 ^ n := Nat.two_pow_pos n
  constructor
  · have h3 := Tensor.radius_le_norm hn x
    have h4 : (2:ℝ) ^ n ≤ 2 ^ k * radius x := by exact_mod_cast h2
    push_cast at h3
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h5 : (2:ℝ) ^ n * 1 ≤ 2 ^ n * (‖point (2 ^ n) x‖ * 2 ^ k) := by
      nlinarith [pow_pos (two_pos (α := ℝ)) k]
    exact le_of_mul_le_mul_left h5 (by positivity)
  · have h3 := Tensor.norm_point_le (L := 2 ^ k) hn (radius_le.mp h1)
    push_cast at h3
    exact h3

theorem profile_small (h : BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν)
    (ha : Ratio.Far.Amplitude i j ν) (hu : Steady i j ν) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ band k n ×ˢ band k n, gap i j ν n p.1 p.2 ≤ η * ((2:ℝ) ^ n) ^ 6 := by
  obtain ⟨a, b, ha0, hc⟩ := hp
  obtain ⟨M, hM, hbd⟩ := mean_bounded h hij ha hu k
  have ht : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  let K : ℝ := 2 * 2 ^ k + 2
  let H : ℝ := M + 2 * |b| * (2 ^ k * 2 ^ k)
  have hH : 0 ≤ H := by positivity
  let F (n : ℕ) (u v : Site) : ℝ := if u ∈ band k n ∧ v ∈ band k n then gap i j ν n u v else 0
  let f (n : ℕ) (q : Space × Space) : ℝ := F n (corner (2 ^ n) q.1) (corner (2 ^ n) q.2)
  let μ := (volume : Measure Space).prod (volume : Measure Space)
  let T := closedBall (0 : Space) K ×ˢ closedBall (0 : Space) K
  have hT : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hinv {n : ℕ} {x : Site} (hx : x ∈ band k n) : ‖point (2 ^ n) x‖⁻¹ ≤ 2 ^ k :=
    inv_le_of_inv_le₀ (by positivity) (band_norm hx).1
  have hF : ∀ᶠ n : ℕ in atTop, ∀ u v : Site, 0 ≤ F n u v ∧ F n u v ≤ H := by
    filter_upwards [hbd, ht.eventually hc] with n h1 h2 u v
    simp only [F]
    split_ifs with h3
    · refine ⟨abs_nonneg _, (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
      · rw [abs_of_nonneg (Chain.mean_triple_nonneg h hij _ 0 u v)]
        exact h1 u v (mem_band.mp h3.1).2 (mem_band.mp h3.2).2
      · have h4 : 0 ≤ coefficient i j ν (2 ^ n) := ha0.le.trans h2.1
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h2.2.trans (le_abs_self b)) two_pos.le)
          (mul_le_mul (hinv h3.1) (hinv h3.2) (by positivity) (by positivity)) (by positivity)
          (by positivity)
    · exact ⟨le_rfl, hH⟩
  have hmem {n : ℕ} {x : Space} (hx : corner (2 ^ n) x ∈ band k n) : x ∈ closedBall (0 : Space) K := by
    have hR : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [mem_closedBall_zero_iff]
    have h2 := Tensor.norm_corner_le hR x
    have h3 := (band_norm hx).2
    have h4 : (2:ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 2 := div_le_self two_pos.le (by exact_mod_cast hR)
    have h5 := norm_sub_norm_le x (point (2 ^ n) (corner (2 ^ n) x))
    rw [norm_sub_rev] at h5
    simp only [K]
    linarith
  have hsup {n : ℕ} {q : Space × Space} (hq : q ∉ T) : f n q = 0 := by
    simp only [f, F]
    exact ite_eq_right fun h1 => hq ⟨hmem h1.1, hmem h1.2⟩
  have hm (n : ℕ) : Measurable (f n) :=
    (measurable_of_countable fun p : Site × Site => F n p.1 p.2).comp
      (((Tensor.measurable_corner _).comp measurable_fst).prodMk
        ((Tensor.measurable_corner _).comp measurable_snd))
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ q, ‖f n q‖ ≤ T.indicator (fun _ => H) q := by
    filter_upwards [hF] with n hF q
    by_cases hq : q ∈ T
    · rw [indicator_of_mem hq, Real.norm_of_nonneg (hF _ _).1]
      exact (hF _ _).2
    · rw [indicator_of_notMem hq, hsup hq, norm_zero]
  have hdom : Integrable (T.indicator fun _ => H) μ :=
    (continuous_const.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet
  have hcorner (x : Space) : Tendsto (fun n : ℕ => point (2 ^ n) (corner (2 ^ n) x)) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun n : ℕ => (2:ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => Tensor.norm_corner_le (Nat.two_pow_pos n) x) h1
  have hlim : Tendsto (fun n => ∫ q, f n q ∂μ) atTop (𝓝 (∫ _, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun n => (hm n).aestronglyMeasurable)
      (hbound.mono fun n hb => .of_forall hb) hdom ?_
    filter_upwards [Chain.ae_generic] with q hq
    have h1 := (Chain.triple_point h hij hr hn he (fun a => (hq a).1) (fun a => (hq a).2.1)
      (fun a => (hq a).2.2)).comp ht
    have hne (x : Space) (hx : ∀ a : Fin 3, x a ≠ 0) : ‖x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 => hx 0 (by simp [h0])
    have h2 : Tendsto (fun n : ℕ => ‖q.1‖⁻¹ * ‖q.2‖⁻¹ -
        ‖point (2 ^ n) (corner (2 ^ n) q.1)‖⁻¹ * ‖point (2 ^ n) (corner (2 ^ n) q.2)‖⁻¹)
        atTop (𝓝 0) := by
      have h3 := (((hcorner q.1).norm.inv₀ (hne _ fun a => (hq a).1)).mul
        ((hcorner q.2).norm.inv₀ (hne _ fun a => (hq a).2.1))).const_sub (‖q.1‖⁻¹ * ‖q.2‖⁻¹)
      rwa [sub_self] at h3
    have h3 : Tendsto (fun n : ℕ => 2 * coefficient i j ν (2 ^ n) * (‖q.1‖⁻¹ * ‖q.2‖⁻¹ -
        ‖point (2 ^ n) (corner (2 ^ n) q.1)‖⁻¹ * ‖point (2 ^ n) (corner (2 ^ n) q.2)‖⁻¹))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using h2.norm.const_mul (2 * |b|))
      filter_upwards [ht.eventually hc] with n h4
      rw [norm_mul, Real.norm_of_nonneg (by linarith [h4.1] : 0 ≤ 2 * coefficient i j ν (2 ^ n))]
      exact mul_le_mul_of_nonneg_right (by linarith [h4.2, le_abs_self b]) (norm_nonneg _)
    have h4 := (h1.add h3).abs
    rw [add_zero, abs_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards with n
    have h5 : Chain.read i j ν [.spot true q.1, .spot true q.2, .pole false 0] (2 ^ n) =
        mean i j ν (2 ^ n) [.site true (corner (2 ^ n) q.1), .site true (corner (2 ^ n) q.2),
          .pole false 0] := by
      simp [Chain.read, Chain.Piece.atom, Chain.Atom.site, Chain.corner_zero]
    simp only [f, F, Function.comp_apply, h5]
    split_ifs
    · rw [gap, Real.norm_eq_abs, abs_abs]
      refine le_of_eq (congrArg _ ?_)
      ring
    · simp
  rw [integral_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), hbound] with n h1 hb
  have h2 := Chain.sum_pair (Nat.one_le_two_pow (n := n)) (band k n) (F := F n)
    (fun u hu v => by simp [F, hu]) (fun u v hv => by simp [F, hv])
    (hdom.mono' (hm n).aestronglyMeasurable (.of_forall hb))
  have h3 : ∑ p ∈ band k n ×ˢ band k n, gap i j ν n p.1 p.2 =
      ∑ p ∈ band k n ×ˢ band k n, F n p.1 p.2 := Finset.sum_congr rfl fun p hp => by
    simp only [F, ite_eq_left (Finset.mem_product.mp hp)]
  rw [h3, h2, mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_right h1.le (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
