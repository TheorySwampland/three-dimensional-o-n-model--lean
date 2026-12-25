module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Flat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Narrow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Remote

/-! One double label against an inner and a far window. The far leg is read like the Laplace
window at a scale next to the inner one, non-gaussianity/arrival/flux.md (1), so the table is
again twice the second charge of the inner scale times the two responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window unit two windowed)
open Threshold (BoundaryState)
open Ratio (relative relative_pos Steady Smooth wave against sixfold)
open Far (prong)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- A bounded window in the middle of the scale `2 ^ n`. -/
structure IsTrim (H : ℝ) (n : ℕ) (f : Window) : Prop where
  support : ∀ x ∈ f.support, 2 ^ n ≤ 32 * radius x ∧ 4 * radius x ≤ 2 ^ n
  height : ∀ x, |f x| ≤ H / 4 ^ n

theorem trim_band {H : ℝ} {n : ℕ} {f : Window} (hf : IsTrim H n f) : f.support ⊆ band 5 n :=
  fun x hx => by
    obtain ⟨h1, h2⟩ := hf.support x hx
    exact mem_band.mpr ⟨by omega, by omega⟩

theorem trim_mass {H : ℝ} {n : ℕ} {f : Window} (hf : IsTrim H n f) (hH : 0 ≤ H) :
    ∑ x ∈ f.support, |f x| ≤ 27 * 8 ^ 5 * H * 2 ^ n := by
  calc _ ≤ ∑ x ∈ band 5 n, |f x| := sum_le_sum_of_subset_of_nonneg (trim_band hf) fun _ _ _ => abs_nonneg _
    _ ≤ #(band 5 n) * (H / 4 ^ n) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x _ => hf.height x
    _ ≤ 27 * 8 ^ 5 * 8 ^ n * (H / 4 ^ n) :=
        mul_le_mul_of_nonneg_right (band_card 5 n) (by positivity)
    _ = _ := by
        rw [show (8:ℝ) ^ n = 4 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
        field_simp

theorem against_prong (f w : Window) :
    against i j ν (prong i j f) w = windowed i j ν {unit 0, unit 0} {f, w} := by
  rw [Duration.windowed, Ratio.re_integral (Duration.continuous_spread i j _ _), against]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [prong, Duration.spread, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  congr 1
  ring

/-- The arithmetic of the three comparisons. -/
theorem leg_arith {A X Y F G T T' r r' v P ζ e : ℝ} (hv : 0 < v) (hr : 0 < r) (hP : 0 ≤ P)
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4) (hF : |F| ≤ P) (hG : |G| ≤ P)
    (hT : |T - v| ≤ ζ * v) (hT' : |T' - v| ≤ ζ * v) (hr' : |r' - r| ≤ ζ * r)
    (h1 : |A - G / T * X| ≤ e * r) (h2 : |X - Y| ≤ e * r) (h3 : |Y - 2 * r' * (F * T')| ≤ e * r) :
    |A - 2 * r * (F * G)| ≤ (e * (1 + 4 * P / v) + 16 * P ^ 2 * ζ) * r := by
  have hT0 : v / 2 ≤ T := by
    have := (abs_le.mp hT).1
    nlinarith
  have hTp : 0 < T := by linarith
  have hGT : |G / T| ≤ 2 * P / v := by
    rw [abs_div, abs_of_pos hTp, div_le_div_iff₀ hTp hv]
    nlinarith
  have hc : |(r' * T' - r * T) / T| ≤ 8 * ζ * r := by
    rw [abs_div, abs_of_pos hTp, div_le_iff₀ hTp]
    have e1 : r' * T' - r * T = (r' - r) * T' + r * ((T' - v) - (T - v)) := by ring
    have h4 : |T'| ≤ 5 / 4 * v := by
      have h5 := abs_sub_abs_le_abs_sub T' v
      rw [abs_of_pos hv] at h5
      nlinarith
    have h6 : |(T' - v) - (T - v)| ≤ 2 * (ζ * v) := (abs_sub _ _).trans (by linarith)
    calc _ ≤ ζ * r * (5 / 4 * v) + r * (2 * (ζ * v)) := by
          rw [e1]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul hr' h4 (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left h6 hr.le
      _ ≤ 8 * ζ * r * (v / 2) := by nlinarith [mul_nonneg (mul_nonneg hζ hr.le) hv.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hT0 (by positivity)
  have e0 : A - 2 * r * (F * G) = (A - G / T * X) + G / T * (X - Y) +
      G / T * (Y - 2 * r' * (F * T')) + 2 * (F * G) * ((r' * T' - r * T) / T) := by
    field_simp
    ring
  have hFG : |2 * (F * G)| ≤ 2 * P ^ 2 := by
    rw [abs_mul, abs_mul, abs_two, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hF hG (abs_nonneg _) hP) two_pos.le
  have k1 : |G / T * (X - Y)| ≤ 2 * P / v * (e * r) := by
    rw [abs_mul]; exact mul_le_mul hGT h2 (abs_nonneg _) (by positivity)
  have k2 : |G / T * (Y - 2 * r' * (F * T'))| ≤ 2 * P / v * (e * r) := by
    rw [abs_mul]; exact mul_le_mul hGT h3 (abs_nonneg _) (by positivity)
  have k3 : |2 * (F * G) * ((r' * T' - r * T) / T)| ≤ 2 * P ^ 2 * (8 * ζ * r) := by
    rw [abs_mul]; exact mul_le_mul hFG hc (abs_nonneg _) (by positivity)
  rw [e0]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 k1)) k2)) k3)).trans (le_of_eq ?_)
  ring

/-- One double label against an inner and a far window. -/
theorem one_leg (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ M n₀ : ℕ, ∀ l ≥ n₀, ∀ n ≥ l + M, ∀ f g : Window, IsTrim H l f → IsTrim H n g →
      |windowed i j ν {unit 0, unit 0} {f, g} - 2 * relative i j ν l *
        (two i j ν (unit 0) f * two i j ν (unit 0) g)| ≤ ε * relative i j ν l := by
  have hs := setting hN h hij hq
  have hpos := relative_pos h hij
  obtain ⟨v, hv, hwave, -⟩ := id hm
  obtain ⟨L, hL, hshape⟩ := response_shape hs.newton h.stationary hs.amplitude h hij 5 hH
  obtain ⟨μ, e, hc, C, hC, ht⟩ := Far.exists_cost h hij
  set Z : ℝ := 27 * 8 ^ 5 * H with hZ
  have hZ0 : 0 ≤ Z := by positivity
  obtain ⟨K, hK, hnarrow⟩ := Far.narrow_window h hij hs.amplitude hu (16 * Z)
  set P := L + 1
  have hP : 0 ≤ P := by positivity
  -- the sizes of the errors
  set d := ε / (2 * (1 + 4 * P / v)) with hd
  have hd0 : 0 < d := by positivity
  set ζ := min (1 / 4) (ε / (32 * (P ^ 2 + 1))) with hζ
  have hζ0 : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hfin : d * (1 + 4 * P / v) + 16 * P ^ 2 * ζ ≤ ε := by
    have h1 : d * (1 + 4 * P / v) = ε / 2 := by rw [hd]; field_simp
    have h2 : ζ ≤ ε / (32 * (P ^ 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  obtain ⟨M, m₀, hnear⟩ := Far.Near.sixfold_near Far.Near.analytic hN h hij hq (1 / 32) (1 / 4)
    (d / (2 * √K * Z + 1)) (by norm_num) (by positivity)
  set c := 3 * QuantumFieldTheory.SpinField.OrderedPhase.Flat.curvature Ratio.bump
  have hc0 : 0 ≤ c := mul_nonneg (by norm_num)
    (QuantumFieldTheory.SpinField.OrderedPhase.Flat.curvature_nonneg _)
  have hrest : Tendsto (fun l => 3 * √(C * Ratio.rest μ (l + 2)) * (2 * √K)) atTop (𝓝 0) := by
    have h1 := (((Ratio.rest_tendsto μ).comp (tendsto_add_atTop_nat 2)).const_mul C).sqrt
    have h2 := (h1.const_mul 3).mul_const (2 * √K)
    simpa using h2
  have hclose : ∀ᶠ n : ℕ in atTop, |two i j ν (unit 0) (wave n) - v| < ζ * v := by
    have h1 := (hwave.sub_const v).abs
    rw [sub_self, abs_zero] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  have hsteady : ∀ᶠ l : ℕ in atTop, |relative i j ν (l + 2) / relative i j ν l - 1| < ζ := by
    have h1 := ((Ratio.near_tendsto hpos hu 2).sub_const 1).abs
    rw [sub_self, abs_zero] at h1
    exact h1.eventually (gt_mem_nhds hζ0)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp ((hshape 1 one_pos).and hclose)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp ((hnarrow.and hsteady).and
    ((hrest.eventually (gt_mem_nhds hd0)).and (sharp h hij hs hu hm 7 (H := max (16 * H) c)
      (le_max_of_le_right hc0) (half_pos hd0))))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp (relative_back h hij hu 4)
  refine ⟨M + 2, m₀ + n₁ + n₂ + n₃ + 8, fun l hl n hn f g hf hg => ?_⟩
  set r := relative i j ν l
  have hr : 0 < r := hpos l
  obtain ⟨⟨hnarrow, -⟩, -⟩ := hn₂ (l - 4) (by omega)
  obtain ⟨⟨-, hsteady⟩, hrest, -⟩ := hn₂ l (by omega)
  obtain ⟨-, -, hsharp⟩ := hn₂ (l + 2) (by omega)
  have hback := hn₃ l (by omega)
  have p2 {a b : ℕ} (hab : a ≤ b) : 2 ^ (b - a) * 2 ^ a = 2 ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  -- the reflected squares
  set B := sixfold ν (prong i j f) (2 ^ l)
  have hB : √B ≤ 2 * √K * r := by
    have h4 := p2 (show 4 ≤ l by omega)
    norm_num at h4
    have h1 := hnarrow f (fun y hy => by
      obtain ⟨h1, h2⟩ := hf.support y hy
      constructor <;> omega) (by
        refine (trim_mass hf hH).trans (le_of_eq ?_)
        have h5 : (2:ℝ) ^ (l - 4) * 16 = 2 ^ l := by exact_mod_cast h4
        rw [← h5]; ring)
    rw [Nat.sub_add_cancel (by omega)] at h1
    have h2 : B ≤ K * (2 * r) ^ 2 := h1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _).le hback 2) hK)
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]; ring
  have hloc : Ratio.IsLocal i j (prong i j f) (2 ^ (l - 2)) := by
    refine Ratio.triple_local (unit 0) f ?_ fun x hx => radius_le.mp ?_
    · refine Finsupp.support_single_subset.trans ?_
      simp [box]
    · have h4 := p2 (show 2 ≤ l by omega)
      have := (hf.support x hx).2
      omega
  have hB0 : 0 ≤ B := Ratio.sixfold_nonneg (Growth.reflected h).1 hloc
    (Nat.pow_le_pow_right two_pos (by omega))
  set T := two i j ν (unit 0) (wave n)
  -- the far leg
  have h1 : |against i j ν (prong i j f) g - two i j ν (unit 0) g / T *
      against i j ν (prong i j f) (wave n)| ≤ d * r := by
    have hq1 (y : Site) (hy : y ∈ g.support) : |against i j ν (prong i j f) (unit y) -
        charge i j 1 ν y / T * against i j ν (prong i j f) (wave n)| ≤
          d / (2 * √K * Z + 1) * (2 * √K * r) / 2 ^ n := by
      obtain ⟨h5, h6⟩ := hg.support y hy
      have h5' : (2:ℝ) ^ n ≤ 32 * radius y := by exact_mod_cast h5
      have h6' : (4:ℝ) * radius y ≤ 2 ^ n := by exact_mod_cast h6
      have h7 := hnear (l - 2) (by omega) n (by omega) _ hloc y
        (by rw [Far.rad_eq_radius]; linarith) (by rw [Far.rad_eq_radius]; linarith)
      rw [Nat.sub_add_cancel (by omega)] at h7
      exact h7.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity))
        (by positivity))
    have e1 : against i j ν (prong i j f) g - two i j ν (unit 0) g / T *
        against i j ν (prong i j f) (wave n) = ∑ y ∈ g.support, g y * (against i j ν (prong i j f)
          (unit y) - charge i j 1 ν y / T * against i j ν (prong i j f) (wave n)) := by
      rw [Far.Near.against_sum hloc.continuous g, Finsupp.sum,
        Combine.two_origin h.stationary subset_rfl, sum_div, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e1]
    calc _ ≤ ∑ y ∈ g.support, |g y| * (d / (2 * √K * Z + 1) * (2 * √K * r) / 2 ^ n) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hq1 y hy) (abs_nonneg _)
      _ ≤ Z * 2 ^ n * (d / (2 * √K * Z + 1) * (2 * √K * r) / 2 ^ n) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (trim_mass hg hH) (by positivity)
      _ = d * r * (2 * √K * Z / (2 * √K * Z + 1)) := by field_simp
      _ ≤ d * r * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
          (by positivity)
      _ = _ := mul_one _
  -- the transport between the scales
  have h2 : |against i j ν (prong i j f) (wave n) - against i j ν (prong i j f) (wave (l + 2))| ≤
      d * r := by
    have h5 := Ratio.transport_interval hc (C := C) ht hloc (l := l + 2) (b := n) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h5
    have h0 (n : ℕ) : 0 ≤ μ n := (hc.error n).trans (hc.left n)
    refine h5.trans ?_
    have h6 : √(C * B * ∑ n ∈ Ico (l + 2) n, μ n) ≤ √(C * Ratio.rest μ (l + 2)) * √B := by
      rw [mul_right_comm]
      have h7 := Ratio.interval_le_rest h0 hc.summable (l + 2) n
      have h8 : 0 ≤ ∑ n ∈ Ico (l + 2) n, μ n := sum_nonneg fun n _ => h0 n
      rw [← Real.sqrt_mul' _ hB0]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hC)
        hB0)
    calc _ ≤ 3 * (√(C * Ratio.rest μ (l + 2)) * (2 * √K * r)) := by
          refine mul_le_mul_of_nonneg_left (h6.trans ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
      _ = 3 * √(C * Ratio.rest μ (l + 2)) * (2 * √K) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrest.le hr.le
  -- the reading at the comparable scale
  have hr2 : |relative i j ν (l + 2) - r| ≤ ζ * r := by
    have e1 : relative i j ν (l + 2) - r = (relative i j ν (l + 2) / r - 1) * r := by field_simp
    rw [e1, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hsteady.le hr.le
  have h3 : |against i j ν (prong i j f) (wave (l + 2)) - 2 * relative i j ν (l + 2) *
      (two i j ν (unit 0) f * two i j ν (unit 0) (wave (l + 2)))| ≤ d * r := by
    rw [against_prong]
    have hpw : (4:ℝ) ^ (l + 2) = 16 * 4 ^ l := by rw [pow_add]; ring
    refine (hsharp f (wave (l + 2)) (fun x hx => ?_) (fun x hx => ?_) (fun x => ?_)
      fun x => ?_).trans ?_
    · obtain ⟨h5, h6⟩ := hf.support x hx
      refine mem_band.mpr ⟨?_, ?_⟩ <;> rw [pow_add] <;> omega
    · obtain ⟨h5, h6⟩ := mem_band.mp (wave_band (by omega) hx)
      exact mem_band.mpr ⟨by omega, by omega⟩
    · refine (hf.height x).trans ?_
      rw [hpw, div_le_div_iff₀ (by positivity) (by positivity)]
      have := le_max_left (16 * H) c
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) l]
    · exact (Ratio.abs_wave_le _ x).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · have h5 := (abs_le.mp hr2).2
      have h6 : ζ ≤ 1 / 4 := min_le_left _ _
      have h7 : relative i j ν (l + 2) ≤ 2 * r := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h7 (half_pos hd0).le]
  have hresp {w : Window} {n : ℕ} (hn : n₁ ≤ n) (hw : IsTrim H n w) : |two i j ν (unit 0) w| ≤ P := by
    obtain ⟨h5, h6⟩ := (hn₁ n hn).1 w (trim_band hw) hw.height
    have h7 := abs_sub_abs_le_abs_sub (two i j ν (unit 0) w) (∑ x ∈ band 5 n, w x *
      (axial i j ν (2 ^ n) * ‖Tensor.point (2 ^ n) x‖⁻¹))
    rw [abs_sub_comm] at h7
    simp only [P]
    linarith
  rw [← against_prong]
  exact (leg_arith hv hr hP hζ0.le (min_le_left _ _) (hresp (by omega) hf) (hresp (by omega) hg)
    (hn₁ n (by omega)).2.le (hn₁ (l + 2) (by omega)).2.le hr2 h1 h2 h3).trans
      (mul_le_mul_of_nonneg_right hfin hr.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
