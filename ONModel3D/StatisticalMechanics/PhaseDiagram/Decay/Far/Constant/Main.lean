module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Translate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Swap

/-! The double label of an inner scale under two far legs reads the second charge at the outer
scale, up to the relative distance of the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Duration (Window window windowed two unit slot slot_apply spread windowed_re window_unit
  continuous_window continuous_spread windowed_unbalanced)
open Ratio (wave bump relative relative_pos cross abs_wave_le)
open Ratio.Far (seed seed_nonneg sum_seed)
open Ratio.Trace (slide slide_apply)
open Combine (windowed_slide slide_unit)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The sites at the scale `n`. -/
def zone (n : ℕ) : Finset Site := (box (2 ^ (n + 3))).filter fun y => 2 ^ n ≤ 4 * radius y

theorem zone_card (n : ℕ) : (#(zone n) : ℝ) ≤ 4913 * 8 ^ n := by
  have h1 : #(zone n) ≤ (17 * 2 ^ n) ^ 3 := by
    refine (card_filter_le _ _).trans ?_
    rw [Pressure.box_card]
    refine Nat.pow_le_pow_left ?_ 3
    have := Nat.one_le_two_pow (n := n)
    rw [pow_add]; omega
  calc (#(zone n) : ℝ) ≤ ((17 * 2 ^ n) ^ 3 : ℕ) := by exact_mod_cast h1
    _ = _ := by
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]; norm_num

theorem wave_radius {n : ℕ} (hn : 4 ≤ n) {y : Site} (hy : wave n y ≠ 0) :
    2 ^ n ≤ 2 * radius y ∧ radius y ≤ 2 ^ (n + 2) := by
  constructor
  · by_contra hlt
    refine hy ?_
    have h1 : ‖y‖ ≤ (2:ℝ) ^ n / 2 := by
      rw [← Growth.radius_cast]
      have : (2 * radius y : ℝ) ≤ 2 ^ n := by exact_mod_cast (not_le.mp hlt).le
      linarith
    rw [Ratio.wave_apply, Ratio.lap_zero hn h1, ite_self]
  · exact radius_le.mpr (Ratio.Far.wave_support n (Finsupp.mem_support_iff.mpr hy))

theorem slide_back (x : Site) (w : Window) : slide x (slide (-x) w) = w := by
  ext y
  rw [slide_apply, slide_apply, sub_neg_eq_add, sub_add_cancel]

/-- The change of a table with an equal pair. -/
theorem pair_change (P : Multiset Window) (w w' : Window) :
    windowed i j ν P {w', w'} - windowed i j ν P {w, w} =
      windowed i j ν P {w' - w, w'} + windowed i j ν P {w' - w, w} := by
  have g1 := (slot i j ν P {w'}).map_sub w' w
  have g2 := (slot i j ν P {w}).map_sub w' w
  simp only [slot_apply] at g1 g2
  have g3 : windowed i j ν P (w ::ₘ {w'}) = windowed i j ν P (w' ::ₘ {w}) :=
    congrArg (windowed i j ν P) (Multiset.pair_comm w w')
  rw [g3] at g1
  simp only [Multiset.insert_eq_cons]
  rw [g1, g2]
  ring

theorem cross_shift (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ, a + 3 ≤ n →
      ∀ x ∈ box (2 ^ a), |windowed i j ν {unit x, unit x} {wave n, wave n} / 2 - cross i j ν n n| ≤
        K * (2 ^ a / 2 ^ n) * relative i j ν n := by
  obtain ⟨K, hK, n₀, ht⟩ := triple_far_le hN h hij hq
  obtain ⟨L, hL, hs⟩ := wave_shift
  have hC := curvature_nonneg bump
  set c := 3 * curvature bump
  refine ⟨4913 ^ 2 * L * c * K, by positivity, n₀ + 4, fun n hn a ha x hx => ?_⟩
  have hx' : radius x ≤ 2 ^ a := radius_le.mpr hx
  have hpa : 8 * 2 ^ a ≤ 2 ^ n := by
    calc 8 * 2 ^ a = 2 ^ (a + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos ha
  let w := wave n
  let w' := slide (-x) w
  let o := w' - w
  have hw' (y : Site) : w' y = w (y + x) := by simp only [w', slide_apply, sub_neg_eq_add]
  have hsw : w.support ⊆ zone n := fun y hy => by
    obtain ⟨g1, g2⟩ := wave_radius (by omega) (Finsupp.mem_support_iff.mp hy)
    refine mem_filter.mpr ⟨radius_le.mp (g2.trans (Nat.pow_le_pow_right two_pos (by omega))), by omega⟩
  have hsw' : w'.support ⊆ zone n := fun y hy => by
    rw [Finsupp.mem_support_iff, hw'] at hy
    obtain ⟨g1, g2⟩ := wave_radius (by omega) hy
    have g3 := Growth.radius_add y x
    have g4 := Growth.radius_add (y + x) (-x)
    rw [Growth.radius_neg, add_neg_cancel_right] at g4
    have e1 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    have e2 : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [pow_add]; ring
    exact mem_filter.mpr ⟨radius_le.mp (by omega), by omega⟩
  have hso : o.support ⊆ zone n := Finsupp.support_sub.trans (union_subset hsw' hsw)
  have bw (y : Site) : |w y| ≤ c / 4 ^ n := abs_wave_le n y
  have bw' (y : Site) : |w' y| ≤ c / 4 ^ n := by rw [hw']; exact abs_wave_le n _
  have bo (y : Site) : |o y| ≤ L * 2 ^ a / 8 ^ n := by
    simp only [o]
    rw [Finsupp.sub_apply, hw']
    refine (hs n y x).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL)
      (by positivity))
    rw [← Growth.radius_cast]; exact_mod_cast hx'
  have hT (y : Site) (hy : y ∈ zone n) (y' : Site) (hy' : y' ∈ zone n) :
      |windowed i j ν {unit 0, unit 0} {unit y, unit y'}| ≤ K * relative i j ν n / 4 ^ n := by
    rw [Leg.triple_unit]
    obtain ⟨g1, g2⟩ := mem_filter.mp hy
    obtain ⟨g3, g4⟩ := mem_filter.mp hy'
    exact ht n (by omega) y y' g2 (radius_le.mpr g1) g4 (radius_le.mpr g3)
  have hu := (relative_pos h hij n).le
  have key {g : Window} (hg : g.support ⊆ zone n) (bg : ∀ y, |g y| ≤ c / 4 ^ n) :
      |windowed i j ν {unit 0, unit 0} {o, g}| ≤
        4913 ^ 2 * L * c * K * (2 ^ a / 2 ^ n) * relative i j ν n := by
    refine (pair_bound _ hso hg bo bg hT).trans ?_
    have hz := zone_card n
    calc _ ≤ (4913 * 8 ^ n * (L * 2 ^ a / 8 ^ n)) * (4913 * 8 ^ n * (c / 4 ^ n)) *
          (K * relative i j ν n / 4 ^ n) := by gcongr
      _ = _ := by
          rw [show (8:ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num,
            show (4:ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          field_simp
  have e1 : windowed i j ν {unit x, unit x} {w, w} = windowed i j ν {unit 0, unit 0} {w', w'} := by
    have := windowed_slide (i := i) (j := j) h.stationary x {unit 0, unit 0} {w', w'}
    rw [← this]
    simp [slide_unit, w', slide_back]
  have e2 := pair_change (i := i) (j := j) (ν := ν) {unit 0, unit 0} w w'
  change |windowed i j ν {unit x, unit x} {w, w} / 2 - windowed i j ν {unit 0, unit 0} {w, w} / 2| ≤ _
  rw [← sub_div, e1, e2, abs_div, abs_two]
  have := abs_add_le (windowed i j ν {unit 0, unit 0} {o, w'}) (windowed i j ν {unit 0, unit 0} {o, w})
  linarith [key hsw' bw', key hsw bw]

/-- One double label under two far legs. -/
theorem site_far (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x : Site) (w : Window) :
    ∫ σ, (coord i j (σ x) ^ 2).re * far i j w w σ ∂ν.toMeasure =
      windowed i j ν {unit x, unit x} {w, w} / 2 := by
  have h1 : windowed i j ν {unit x, unit x, w, w} 0 = 0 := windowed_unbalanced h hij (by simp)
  have hi (P M : Multiset Window) : Integrable (fun σ => (spread i j P M σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (continuous_spread i j P M)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 (σ : SpinConfiguration N) : (coord i j (σ x) ^ 2).re * far i j w w σ =
      (spread i j {unit x, unit x} {w, w} σ).re / 2 + (spread i j {unit x, unit x, w, w} 0 σ).re / 2 := by
    simp only [far, spread, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_zero, Multiset.prod_zero, window_unit]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_one]
    ring
  simp only [h2]
  rw [integral_add ((hi _ _).div_const 2) ((hi _ _).div_const 2), integral_div, integral_div,
    ← windowed_re, ← windowed_re, h1, zero_div, add_zero]

theorem main_term (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ, a + 3 ≤ n →
      ∀ u : ℝ, 0 < u → |∫ σ, hard i j a u σ * far i j (wave n) (wave n) σ ∂ν.toMeasure -
        cross i j ν n n / u| ≤ K * (2 ^ a / 2 ^ n) * (relative i j ν n / u) := by
  obtain ⟨K, hK, n₀, hs⟩ := cross_shift hN h hij hq
  refine ⟨K, hK, n₀, fun n hn a ha u hu => ?_⟩
  have hc (x : Site) : Integrable (fun σ => seed (2 ^ a) x / u * ((coord i j (σ x) ^ 2).re *
      far i j (wave n) (wave n) σ)) ν.toMeasure :=
    (continuous_const.mul ((Complex.continuous_re.comp ((Growth.continuous_site i j x).pow 2)).mul
      (Complex.continuous_re.comp ((continuous_window i j _).mul
        (continuous_window i j _))))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e1 : ∫ σ, hard i j a u σ * far i j (wave n) (wave n) σ ∂ν.toMeasure =
      ∑ x ∈ box (2 ^ a), seed (2 ^ a) x / u * (windowed i j ν {unit x, unit x} {wave n, wave n} / 2) := by
    simp only [hard, twin, sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun x _ => hc x]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, site_far h hij]
  have e2 : cross i j ν n n / u = ∑ x ∈ box (2 ^ a), seed (2 ^ a) x / u * cross i j ν n n := by
    rw [← sum_mul, ← sum_div, sum_seed subset_rfl]; ring
  rw [e1, e2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x ∈ box (2 ^ a), seed (2 ^ a) x / u * (K * (2 ^ a / 2 ^ n) * relative i j ν n) := by
        refine sum_le_sum fun x hx => ?_
        have h0 : 0 ≤ seed (2 ^ a) x / u := div_nonneg (seed_nonneg _ x) hu.le
        rw [← mul_sub, abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hs n hn a ha x hx) h0
    _ = _ := by rw [← sum_mul, ← sum_div, sum_seed subset_rfl]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
