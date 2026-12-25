module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Profile
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Main
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Expansion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Bounded

/-! One double label against two bounded windows of a band is the second charge times the
product of the two responses, reconnect/backward.md (6) with the constant of plateau/drift.md (3).
The constant is read from the Laplace windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window unit two windowed windowed_unit)
open Tensor (point)
open Threshold (BoundaryState)
open Growth (triple)
open Ratio (relative relative_pos Steady Smooth wave)
open Far.Constant (slot_expand)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Chain (mean Positive Null Expansion Regular coefficient)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem band_card (k n : ℕ) : (#(band k n) : ℝ) ≤ 27 * 8 ^ k * 8 ^ n := by
  have h1 : #(band k n) ≤ (3 * (2 ^ k * 2 ^ n)) ^ 3 := by
    refine (card_filter_le _ _).trans ?_
    rw [Pressure.box_card]
    refine Nat.pow_le_pow_left ?_ 3
    have := Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos n)
    omega
  calc (#(band k n) : ℝ) ≤ ((3 * (2 ^ k * 2 ^ n)) ^ 3 : ℕ) := by exact_mod_cast h1
    _ = _ := by
      push_cast
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 3, mul_comm n 3, pow_mul, pow_mul]
      norm_num
      ring

/-- One double label against two windows, site by site. -/
theorem legs_sum {S : Finset Site} {f g : Window} (hf : f.support ⊆ S) (hg : g.support ⊆ S) :
    windowed i j ν {unit 0, unit 0} {f, g} = ∑ u ∈ S, ∑ v ∈ S, f u * g v * triple i j ν 0 u v := by
  have h1 (u : Site) : windowed i j ν {unit 0, unit 0} (unit u ::ₘ {g}) =
      ∑ v ∈ S, g v * triple i j ν 0 u v := by
    rw [show unit u ::ₘ {g} = g ::ₘ {unit u} from Multiset.pair_comm _ _, slot_expand,
      Finsupp.sum_of_support_subset _ hg _ (by simp)]
    refine sum_congr rfl fun v _ => ?_
    have h2 := windowed_unit i j ν {0, 0} {u, v}
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h2
    rw [show unit v ::ₘ {unit u} = unit u ::ₘ {unit v} from Multiset.pair_comm _ _]
    simp only [triple, Multiset.insert_eq_cons, ← h2]
  change windowed i j ν _ (f ::ₘ {g}) = _
  rw [slot_expand, Finsupp.sum_of_support_subset _ hf _ (by simp)]
  refine sum_congr rfl fun u _ => ?_
  rw [h1, mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- The response of the origin against its Newton shape. -/
theorem response_shape (hn : Ratio.Far.Newtonian i j ν) (ht : IsTranslationInvariant ν)
    (ha : Ratio.Far.Amplitude i j ν) (h : BoundaryState β ν) (hij : i ≠ j) (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ f : Window, f.support ⊆ band k n →
      (∀ x, |f x| ≤ H / 4 ^ n) →
        |∑ x ∈ band k n, f x * (axial i j ν (2 ^ n) * ‖point (2 ^ n) x‖⁻¹)| ≤ L ∧
        |∑ x ∈ band k n, f x * (axial i j ν (2 ^ n) * ‖point (2 ^ n) x‖⁻¹) - two i j ν (unit 0) f| ≤
          η := by
  obtain ⟨A, hA, ha⟩ := ha
  have hp : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  let G := 27 * 8 ^ k * H * (2 * A)
  have hG : 0 ≤ G := by positivity
  refine ⟨G * 2 ^ k, by positivity, fun η hη => ?_⟩
  filter_upwards [hp.eventually (ha.eventually (gt_mem_nhds (by linarith : A < 2 * A))),
    hp.eventually (hn ((2:ℝ) ^ k)⁻¹ (2 * 2 ^ k) (η / (G + 1)) (by positivity) (by positivity))]
    with n h1 h2 f hf hb
  have hg := Growth.axial_pos h hij (2 ^ n)
  set g := axial i j ν (2 ^ n)
  have hsum {F : Site → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ x ∈ band k n, |F x| ≤ g * c) :
      |∑ x ∈ band k n, f x * F x| ≤ G * c := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _x ∈ band k n, H / 4 ^ n * (g * c) := sum_le_sum fun x hx => by
          rw [abs_mul]
          exact mul_le_mul (hb x) (hF x hx) (abs_nonneg _) (by positivity)
      _ = #(band k n) * (H / 4 ^ n * (g * c)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 27 * 8 ^ k * 8 ^ n * (H / 4 ^ n * (g * c)) :=
          mul_le_mul_of_nonneg_right (band_card k n) (by positivity)
      _ = 27 * 8 ^ k * H * c * (2 ^ n * g) := by
          rw [show (8:ℝ) ^ n = 4 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ 27 * 8 ^ k * H * c * (2 * A) := by
          push_cast at h1
          exact mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = _ := by simp only [G]; ring
  refine ⟨hsum (by positivity) fun x hx => ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ (by positivity) (band_norm hx).1) hg.le
  · rw [Combine.two_origin ht hf, ← sum_sub_distrib]
    simp only [← mul_sub]
    refine (hsum (c := η / (G + 1)) (by positivity) fun x hx => ?_).trans ?_
    · have h3 := h2 x (band_norm hx).1 (band_norm hx).2
      have e : g * ‖point (2 ^ n) x‖⁻¹ - charge i j 1 ν x =
          -(g * (charge i j 1 ν x / g - ‖point (2 ^ n) x‖⁻¹)) := by field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_pos hg]
      exact mul_le_mul_of_nonneg_left h3 hg.le
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-- The facts about the ordinary field and the second charge which are used here. -/
structure Setting (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  newton : Ratio.Far.Newtonian i j ν
  amplitude : Ratio.Far.Amplitude i j ν
  regular : Regular i j ν
  null : Null i j ν
  expansion : Expansion i j ν
  positive : Positive i j ν

theorem setting (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν) :
    Setting i j ν := by
  have hn := Frame.newtonian hN h hij hq
  have hf : Chain.IsFree i j ν := ⟨hn, Frame.wick hN h hij hq⟩
  have hr := Chain.regular hN h hij hf
  have hb := Chain.bounded h hij hr hf
  have hnull := Chain.null h hij hb hf
  have he := Chain.expansion h hij hf hr hnull (Chain.collar_mean h hij hb hf)
  exact ⟨hn, Frame.amplitude hN h hij hq, hr, hnull, he, Chain.positive h hij hr hb hnull he⟩

/-- One double label against two windows of a band, with the coefficient of the scale. -/
theorem flat (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν) (hu : Steady i j ν) (k : ℕ)
    {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ f g : Window,
      f.support ⊆ band k n → g.support ⊆ band k n → (∀ x, |f x| ≤ H / 4 ^ n) →
        (∀ x, |g x| ≤ H / 4 ^ n) →
          |windowed i j ν {unit 0, unit 0} {f, g} - 2 * √2 * coefficient i j ν (2 ^ n) *
            relative i j ν n * (two i j ν (unit 0) f * two i j ν (unit 0) g)| ≤ ε * relative i j ν n := by
  obtain ⟨L, hL, hshape⟩ := response_shape hs.newton h.stationary hs.amplitude h hij k hH
  obtain ⟨A, hA, ha⟩ := hs.amplitude
  obtain ⟨a, b, ha0, hc⟩ := hs.positive
  have hp : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  let K := (2 * A) ^ 2 * H ^ 2
  let Q := 4 * |b| * (2 * L + 1)
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  let η := min 1 (ε / (2 * (Q + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hQη : Q * η ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * (Q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  filter_upwards [hshape η hη, hp.eventually (ha.eventually (gt_mem_nhds (by linarith : A < 2 * A))),
    hp.eventually hc, profile_small h hij hs.regular hs.null hs.expansion ⟨a, b, ha0, hc⟩
      ⟨A, hA, ha⟩ hu k (η := ε / (4 * (K + 1))) (by positivity)] with n h1 h2 h3 h4 f g hf hg hbf hbg
  have hrel := relative_pos h hij n
  have hax := Growth.axial_pos h hij (2 ^ n)
  have hroot : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hroot0 : 0 ≤ √2 := Real.sqrt_nonneg _
  obtain ⟨x1, x2⟩ := h1 f hf hbf
  obtain ⟨y1, y2⟩ := h1 g hg hbg
  set r := relative i j ν n
  set e := axial i j ν (2 ^ n)
  set c := coefficient i j ν (2 ^ n)
  set S := band k n
  set P : Site → ℝ := fun x => ‖point (2 ^ n) x‖⁻¹
  set X := ∑ x ∈ S, f x * (e * P x)
  set Y := ∑ x ∈ S, g x * (e * P x)
  have hc0 : 0 ≤ c := ha0.le.trans h3.1
  have hcb : c ≤ |b| := h3.2.trans (le_abs_self b)
  -- the profile
  have hmain : |windowed i j ν {unit 0, unit 0} {f, g} - 2 * √2 * c * r * (X * Y)| ≤ ε / 2 * r := by
    have e1 : windowed i j ν {unit 0, unit 0} {f, g} - 2 * √2 * c * r * (X * Y) =
        ∑ u ∈ S, ∑ v ∈ S, √2 * r * e ^ 2 * (f u * g v * (mean i j ν (2 ^ n)
          [.site true u, .site true v, .pole false 0] - 2 * c * (P u * P v))) := by
      rw [legs_sum hf hg]
      simp only [X, Y]
      rw [sum_mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [Chain.mean_triple h hij, double_unit h hij]
      change f u * g v * triple i j ν 0 u v - _ = √2 * r * e ^ 2 * (f u * g v *
        (triple i j ν 0 u v / (√2 * r * e * e) - _))
      have : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
    rw [e1]
    have e2 : ∑ u ∈ S, ∑ v ∈ S, |√2 * r * e ^ 2 * (f u * g v * (mean i j ν (2 ^ n)
        [.site true u, .site true v, .pole false 0] - 2 * c * (P u * P v)))| ≤
        √2 * r * e ^ 2 * (H / 4 ^ n * (H / 4 ^ n)) * ∑ p ∈ S ×ˢ S, gap i j ν n p.1 p.2 := by
      rw [sum_product, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √2 * r * e ^ 2), abs_mul, abs_mul, mul_assoc _ _ (gap i j ν n u v)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (hbf u) (hbg v) (abs_nonneg _)
        (by positivity)) le_rfl (abs_nonneg _) (by positivity)) (by positivity)
    refine ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => abs_sum_le_sum_abs _ _).trans e2)).trans ?_
    push_cast at h2
    have h5 : (2 ^ n * e) ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (by positivity) h2.le 2
    calc _ ≤ √2 * r * e ^ 2 * (H / 4 ^ n * (H / 4 ^ n)) * (ε / (4 * (K + 1)) * (2 ^ n) ^ 6) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = √2 * r * (H ^ 2 * (2 ^ n * e) ^ 2) * (ε / (4 * (K + 1))) := by
          rw [show (4:ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ 2 * r * (H ^ 2 * (2 * A) ^ 2) * (ε / (4 * (K + 1))) := by gcongr
      _ = ε / 2 * r * (K / (K + 1)) := by simp only [K]; field_simp; ring
      _ ≤ ε / 2 * r * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
          (by positivity)
      _ = _ := mul_one _
  -- the responses
  have hprod : |X * Y - two i j ν (unit 0) f * two i j ν (unit 0) g| ≤ (2 * L + 1) * η := by
    set X' := two i j ν (unit 0) f
    set Y' := two i j ν (unit 0) g
    have hX' : |X'| ≤ L + 1 := by
      have := abs_sub_abs_le_abs_sub X' X
      rw [abs_sub_comm] at this
      linarith
    have e3 : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h6 := mul_le_mul x2 y1 (abs_nonneg _) hη.le
    have h7 := mul_le_mul hX' y2 (abs_nonneg _) (by positivity)
    linarith
  have hsecond : |2 * √2 * c * r * (X * Y) - 2 * √2 * c * r *
      (two i j ν (unit 0) f * two i j ν (unit 0) g)| ≤ ε / 2 * r := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 * 2 * |b| * r * ((2 * L + 1) * η) := by gcongr
      _ = Q * η * r := by simp only [Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQη hrel.le
  calc _ ≤ _ := abs_sub_le _ (2 * √2 * c * r * (X * Y)) _
    _ ≤ ε / 2 * r + ε / 2 * r := add_le_add hmain hsecond
    _ = _ := by ring

theorem wave_band {n : ℕ} (hn : 4 ≤ n) : (wave n).support ⊆ band 2 n := fun x hx => by
  obtain ⟨h1, h2⟩ := Far.Constant.wave_radius hn (Finsupp.mem_support_iff.mp hx)
  rw [pow_add] at h2
  exact mem_band.mpr ⟨by linarith, by omega⟩

/-- The smooth reading fixes the coefficient. -/
theorem coefficient_sharp (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) :
    Tendsto (fun n : ℕ => √2 * coefficient i j ν (2 ^ n)) atTop (𝓝 1) := by
  obtain ⟨v, hv, h1, h2⟩ := hm
  have h2 := h2 0
  simp only [add_zero] at h2
  have hC : 0 ≤ 3 * QuantumFieldTheory.SpinField.OrderedPhase.Flat.curvature Ratio.bump :=
    mul_nonneg (by norm_num) (QuantumFieldTheory.SpinField.OrderedPhase.Flat.curvature_nonneg _)
  have h3 : Tendsto (fun n : ℕ => √2 * coefficient i j ν (2 ^ n) * two i j ν (unit 0) (wave n) ^ 2)
      atTop (𝓝 (v ^ 2)) := by
    have h4 : Tendsto (fun n : ℕ => √2 * coefficient i j ν (2 ^ n) * two i j ν (unit 0) (wave n) ^ 2 -
        Ratio.cross i j ν n n / relative i j ν n) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((flat h hij hs hu 2 hC hε).and (eventually_ge_atTop 4))
      refine ⟨n₀, fun n hn => ?_⟩
      obtain ⟨h5, h6⟩ := hn₀ n hn
      have h7 := h5 (wave n) (wave n) (wave_band h6) (wave_band h6) (Ratio.abs_wave_le n)
        (Ratio.abs_wave_le n)
      have hr := relative_pos h hij n
      rw [Real.dist_eq, sub_zero, Ratio.cross]
      have e : √2 * coefficient i j ν (2 ^ n) * two i j ν (unit 0) (wave n) ^ 2 -
          windowed i j ν {unit 0, unit 0} {wave n, wave n} / 2 / relative i j ν n =
          -(windowed i j ν {unit 0, unit 0} {wave n, wave n} - 2 * √2 * coefficient i j ν (2 ^ n) *
            relative i j ν n * (two i j ν (unit 0) (wave n) * two i j ν (unit 0) (wave n))) /
              (2 * relative i j ν n) := by field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * relative i j ν n),
        div_lt_iff₀ (by positivity)]
      nlinarith
    simpa using h4.add h2
  have h5 := h3.div (h1.pow 2) (by positivity)
  rw [div_self (by positivity)] at h5
  refine h5.congr' ?_
  filter_upwards [h1.eventually (lt_mem_nhds hv)] with n hn
  exact mul_div_cancel_right₀ _ (by positivity)

/-- One double label against two windows of a band is twice the second charge times the
product of the responses. -/
theorem sharp (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν) (hu : Steady i j ν)
    (hm : Smooth i j ν) (k : ℕ) {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f g : Window, f.support ⊆ band k n → g.support ⊆ band k n →
      (∀ x, |f x| ≤ H / 4 ^ n) → (∀ x, |g x| ≤ H / 4 ^ n) →
        |windowed i j ν {unit 0, unit 0} {f, g} - 2 * relative i j ν n *
          (two i j ν (unit 0) f * two i j ν (unit 0) g)| ≤ ε * relative i j ν n := by
  obtain ⟨L, hL, hshape⟩ := response_shape hs.newton h.stationary hs.amplitude h hij k hH
  have hc := (coefficient_sharp h hij hs hu hm).sub_const 1
  rw [sub_self] at hc
  let η := ε / (4 * ((L + 1) ^ 2 + 1))
  have hη : 0 < η := by positivity
  filter_upwards [flat h hij hs hu k hH (half_pos hε), hshape 1 one_pos,
    hc.abs.eventually (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < η))] with n h1 h2 h3 f g hf hg hbf hbg
  have h4 := h1 f g hf hg hbf hbg
  have hr := relative_pos h hij n
  have hbound {w : Window} (hw : w.support ⊆ band k n) (hb : ∀ x, |w x| ≤ H / 4 ^ n) :
      |two i j ν (unit 0) w| ≤ L + 1 := by
    obtain ⟨h5, h6⟩ := h2 w hw hb
    have h7 := abs_sub_abs_le_abs_sub (two i j ν (unit 0) w)
      (∑ x ∈ band k n, w x * (axial i j ν (2 ^ n) * ‖point (2 ^ n) x‖⁻¹))
    rw [abs_sub_comm] at h7
    linarith
  set X := two i j ν (unit 0) f
  set Y := two i j ν (unit 0) g
  set c := √2 * coefficient i j ν (2 ^ n)
  have h5 : |2 * √2 * coefficient i j ν (2 ^ n) * relative i j ν n * (X * Y) -
      2 * relative i j ν n * (X * Y)| ≤ ε / 2 * relative i j ν n := by
    have e : 2 * √2 * coefficient i j ν (2 ^ n) * relative i j ν n * (X * Y) -
        2 * relative i j ν n * (X * Y) = 2 * relative i j ν n * ((c - 1) * (X * Y)) := by
      simp only [c]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * relative i j ν n), abs_mul, abs_mul]
    have h6 : |X| * |Y| ≤ (L + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul (hbound hf hbf) (hbound hg hbg) (abs_nonneg _) (by positivity)
    have h7 : |c - 1| * (|X| * |Y|) ≤ η * (L + 1) ^ 2 :=
      mul_le_mul h3.le h6 (by positivity) hη.le
    have h8 : η * (L + 1) ^ 2 ≤ ε / 4 := by
      simp only [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (L + 1)]
    nlinarith
  calc _ ≤ _ := abs_sub_le _ (2 * √2 * coefficient i j ν (2 ^ n) * relative i j ν n * (X * Y)) _
    _ ≤ ε / 2 * relative i j ν n + ε / 2 * relative i j ν n := add_le_add h4 h5
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
