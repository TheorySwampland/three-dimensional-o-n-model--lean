module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Leg
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Average

/-! The mass of one double label at an inner site is the second charge of the outer scale, for
an outer window, and for the sum of an outer window at a fixed ratio of scales and a far one.
This is the first of the three inputs of the average mass of two double labels,
replica/reserve.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window unit two windowed slot slot_apply)
open Tensor (point)
open Threshold (BoundaryState)
open Combine (IsShell)
open Ratio (relative relative_pos Steady Smooth)
open Ratio.Trace (slide slide_apply)
open Far.Mixed (Above)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Decay.Graph.State (mass)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {C : ℝ}

theorem norm_point_radius {R : ℕ} (hR : 0 < R) (x : Site) :
    ‖point R x‖ * R ≤ 174 / 100 * radius x := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 : (‖point R x‖ * R) ^ 2 ≤ 3 * (radius x : ℝ) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h2 (k : Fin 3) : ‖point R x k‖ ^ 2 * (R:ℝ) ^ 2 ≤ (radius x : ℝ) ^ 2 := by
      rw [← mul_pow, Tensor.point_apply, Real.norm_eq_abs, abs_div, abs_of_pos hR',
        div_mul_cancel₀ _ hR'.ne']
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := Growth.coord_le x k
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast this
    linarith [h2 0, h2 1, h2 2]
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  nlinarith [sq_nonneg (radius x : ℝ)]

theorem slide_home (y : Site) : slide (-y) (unit y) = unit 0 := by
  rw [slide, unit, Finsupp.mapDomain_single, add_neg_cancel, unit]

theorem slide_origin (h : BoundaryState β ν) (y : Site) (P : Multiset Window) :
    windowed i j ν {unit y, unit y} P = windowed i j ν {unit 0, unit 0} (P.map (slide (-y))) := by
  have h1 := Combine.windowed_slide (i := i) (j := j) h.stationary (-y) {unit y, unit y} P
  rw [← h1]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, slide_home]

/-- The shells seen from an inner site. -/
theorem shift_trim (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν) (C : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ η : ℝ, 0 < η → ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, ∀ W,
      IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W → ∀ y ∈ box (2 ^ m),
        IsTrim H n (slide (-y) W) ∧ |two i j ν (unit 0) (slide (-y) W) - 1| ≤ η := by
  obtain ⟨A, hA, ha⟩ := hs.amplitude
  have hp : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
    (hp.eventually (ha.eventually (lt_mem_nhds (half_lt_self hA))))
  refine ⟨2 * |C| / A, by positivity, fun η hη => ?_⟩
  obtain ⟨M, n₀, hclose⟩ := response_close h hij hs.newton (1 / 8) C (by norm_num : (0:ℝ) < 1 / 16) 2
    (lt_min hη (by norm_num : (0:ℝ) < 1 / 1000))
  refine ⟨M, n₀ + n₁, fun m hm n hn W hW y hy => ?_⟩
  have hR : 0 < 2 ^ n := Nat.two_pow_pos n
  have hR' : (0:ℝ) < 2 ^ n := by positivity
  obtain ⟨h1, h2⟩ := hclose m (by omega) n hn W hW y (by
    have := Tensor.norm_point_le (L := 1) (Nat.two_pow_pos m) (x := y) (by rwa [one_mul])
    simpa using this)
  have h2 := h2.trans (min_le_right _ _)
  have hax := hn₁ n (by omega)
  push_cast at hax
  refine ⟨⟨fun x hx => ?_, fun x => ?_⟩, ?_⟩
  · have h3 := Finsupp.mem_support_iff.mp hx
    rw [slide_apply, sub_neg_eq_add] at h3
    obtain ⟨h4, h5⟩ := hW.support _ h3
    have h7 : ‖point (2 ^ n) x‖ ≤ ‖point (2 ^ n) (x + y)‖ + ‖point (2 ^ n) y‖ := by
      have := Combine.norm_point_add (R := 2 ^ n) (x + y) (-y)
      rw [add_neg_cancel_right] at this
      have e : ‖point (2 ^ n) (-y)‖ = ‖point (2 ^ n) y‖ := by
        have : point (2 ^ n) (-y) = -point (2 ^ n) y := by
          ext k; simp [Tensor.point_apply, neg_div]
        rw [this, norm_neg]
      rwa [e] at this
    have h6 := Combine.norm_point_add (R := 2 ^ n) x y
    have h8 := norm_point_radius hR x
    have h9 := Tensor.radius_le_norm hR x
    push_cast at h8 h9
    constructor
    · have h10 : (1 / 16 - 1 / 1000) * (2:ℝ) ^ n ≤ ‖point (2 ^ n) x‖ * 2 ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) hR'.le
      have : (2:ℝ) ^ n ≤ 32 * radius x := by linarith
      exact_mod_cast this
    · have h10 : ‖point (2 ^ n) x‖ * 2 ^ n ≤ (1 / 8 + 1 / 1000) * (2:ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) hR'.le
      have : (4:ℝ) * radius x ≤ 2 ^ n := by linarith
      exact_mod_cast this
  · rw [slide_apply, abs_of_nonneg (hW.nonneg _)]
    refine (hW.height _).trans ((div_le_div_of_nonneg_right (le_abs_self C) (by
      have := Growth.axial_pos h hij (2 ^ n)
      positivity)).trans ?_)
    have hg := Growth.axial_pos h hij (2 ^ n)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (4:ℝ) ^ n = 2 ^ n * 2 ^ n by
      rw [← mul_pow]; norm_num]
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    have h3 : 0 ≤ |C| * (2 ^ n * 2 ^ n) := by positivity
    calc |C| * (2 ^ n * 2 ^ n) * A ≤ |C| * (2 ^ n * 2 ^ n) * (2 * (2 ^ n * axial i j ν (2 ^ n))) :=
          mul_le_mul_of_nonneg_left (by linarith) h3
      _ = _ := by ring
  · have h3 := Combine.windowed_slide (i := i) (j := j) h.stationary (-y) {unit y} {W}
    simp only [Multiset.map_singleton, slide_home] at h3
    have h4 : two i j ν (unit 0) (slide (-y) W) = two i j ν (unit y) W := h3
    rw [h4]
    exact h1.trans (min_le_left _ _)

/-- Two copies of a sum of two windows. -/
theorem pair_combine (P : Multiset Window) (V W : Window) (t : ℝ) :
    windowed i j ν P {V + t • W, V + t • W} = windowed i j ν P {V, V} +
      2 * t * windowed i j ν P {V, W} + t ^ 2 * windowed i j ν P {W, W} := by
  have g (M : Multiset Window) : windowed i j ν P ((V + t • W) ::ₘ M) =
      windowed i j ν P (V ::ₘ M) + t * windowed i j ν P (W ::ₘ M) := by
    rw [← slot_apply, map_add, map_smul, slot_apply, slot_apply, smul_eq_mul]
  have g2 (A B : Window) : windowed i j ν P (A ::ₘ {B}) = windowed i j ν P (B ::ₘ {A}) :=
    congrArg (windowed i j ν P) (Multiset.pair_comm A B)
  simp only [Multiset.insert_eq_cons]
  rw [g, g2 V, g2 W, g, g, g2 W V]
  ring

theorem mass_pair (W : Window) (y : Site) :
    mass i j ν W {unit y, unit y} = windowed i j ν {unit y, unit y} {W, W} / 2 := by
  rw [mass]
  norm_num [Multiset.replicate_succ, Nat.factorial]

/-- The product of two responses near one. -/
theorem response_product {x y e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hx : |x - 1| ≤ e) (hy : |y - 1| ≤ e) :
    |x * y - 1| ≤ 3 * e := by
  have e1 : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  have h1 : |(x - 1) * (y - 1)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) he).trans (mul_le_of_le_one_right he he1)
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 hx)) hy).trans ?_)
  linarith

/-- One double label at an inner site against a shell. -/
theorem mass_sharp (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν) (hu : Steady i j ν)
    (hm : Smooth i j ν) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, ∀ W,
      IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W → ∀ y ∈ box (2 ^ m),
        |mass i j ν W {unit y, unit y} - relative i j ν n| ≤ ε * relative i j ν n := by
  obtain ⟨H, hH, htrim⟩ := shift_trim h hij hs C
  obtain ⟨M, n₀, hM⟩ := htrim (min 1 (ε / 6)) (lt_min one_pos (by positivity))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (sharp h hij hs hu hm 5 hH hε)
  refine ⟨M, n₀ + n₁, fun m hm n hn W hW y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hM m (by omega) n hn W hW y hy
  have h3 := hn₁ n (by omega) _ _ (trim_band h1) (trim_band h1) h1.height h1.height
  have h4 := response_product (le_min zero_le_one (by positivity)) (min_le_left _ _) h2 h2
  have hr := relative_pos h hij n
  have h5 : 3 * min 1 (ε / 6) ≤ ε / 2 := by linarith [min_le_right 1 (ε / 6)]
  rw [mass_pair, slide_origin h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h3 ⊢
  have h6 := abs_le.mp h3
  have h7 := abs_le.mp (h4.trans h5)
  have h8 := mul_le_mul_of_nonneg_left h7.1 hr.le
  have h9 := mul_le_mul_of_nonneg_left h7.2 hr.le
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

/-- One double label at an inner site against a shell at a fixed ratio and a far shell. -/
theorem mixed_sharp (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, ∀ V W,
      IsShell i j ν (1 / 16) (1 / 8) C (2 ^ (m + Q)) V →
        IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W → ∀ y ∈ box (2 ^ m),
          |windowed i j ν {unit y, unit y} {V, W} / 2 - relative i j ν (m + Q)| ≤
            ε * relative i j ν (m + Q) := by
  obtain ⟨H, hH, htrim⟩ := shift_trim h hij (setting hN h hij hq) C
  obtain ⟨M, n₀, hM⟩ := htrim (min 1 (ε / 6)) (lt_min one_pos (by positivity))
  obtain ⟨M₁, n₁, hn₁⟩ := one_leg hN h hij hq hu hm hH hε
  refine ⟨M, fun Q hQ => ⟨Q + M₁, n₀ + n₁, fun m hm n hn V W hV hW y hy => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hM m (by omega) (m + Q) (by omega) V hV y hy
  obtain ⟨h1', h2'⟩ := hM m (by omega) n (by omega) W hW y hy
  have h3 := hn₁ (m + Q) (by omega) n (by omega) _ _ h1 h1'
  have h4 := response_product (le_min zero_le_one (by positivity)) (min_le_left _ _) h2 h2'
  have hr := relative_pos h hij (m + Q)
  have h5 : 3 * min 1 (ε / 6) ≤ ε / 2 := by linarith [min_le_right 1 (ε / 6)]
  rw [slide_origin h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h3 ⊢
  have h6 := abs_le.mp h3
  have h7 := abs_le.mp (h4.trans h5)
  have h8 := mul_le_mul_of_nonneg_left h7.1 hr.le
  have h9 := mul_le_mul_of_nonneg_left h7.2 hr.le
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

/-- The first input of the average mass of two double labels. -/
theorem above (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ U : ℕ → Window,
      (∀ᶠ m in atTop, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ (m + Q)) (U m)) →
        Above i j ν (1 / 16) (1 / 8) C ε U := by
  have hs := setting hN h hij hq
  set e := min ε 1 / 4 with he
  have he0 : 0 < e := by have := lt_min hε one_pos; positivity
  have he1 : e ≤ 1 / 4 := by rw [he]; linarith [min_le_right ε 1]
  have heε : (1 + e) * (1 + e) ≤ 1 + ε := by
    have : 4 * e ≤ ε := by rw [he]; linarith [min_le_left ε 1]
    nlinarith
  obtain ⟨M, n₀, hM⟩ := mass_sharp h hij hs hu hm C he0
  obtain ⟨Q₀, hQ₀⟩ := mixed_sharp hN h hij hq hu hm C he0
  refine ⟨Q₀ + M, fun Q hQ U hU => ?_⟩
  obtain ⟨M₁, n₁, hM₁⟩ := hQ₀ Q (by omega)
  have hnear := ((Ratio.near_tendsto (relative_pos h hij) hu Q).sub_const 1).abs
  rw [sub_self, abs_zero] at hnear
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hU.and (hnear.eventually (gt_mem_nhds he0)))
  refine ⟨e, he0, 1, one_pos, M + M₁, n₀ + n₁ + n₂, fun m hm n hn _ hrel W hW y hy => ?_⟩
  obtain ⟨hUm, hQm⟩ := hn₂ m (by omega)
  have hr := relative_pos h hij m
  have hstep {x a : ℝ} (hx : |x - a| ≤ e * a) (ha : |a / relative i j ν m - 1| ≤ e) :
      x ≤ (1 + ε) * relative i j ν m := by
    have h1 : a ≤ (1 + e) * relative i j ν m := by
      have := (abs_le.mp ha).2
      rw [sub_le_iff_le_add, div_le_iff₀ hr] at this
      linarith
    calc x ≤ (1 + e) * a := by linarith [(abs_le.mp hx).2]
      _ ≤ (1 + e) * ((1 + e) * relative i j ν m) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + e) * (1 + e) * relative i j ν m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right heε hr.le
  have h1 := hstep (hM m (by omega) n (by omega) W hW y hy) hrel
  have h2 := hstep (hM m (by omega) (m + Q) (by omega) (U m) hUm y hy) hQm.le
  have h3 := hstep (hM₁ m (by omega) n (by omega) (U m) W hUm hW y hy) hQm.le
  refine ⟨h1, fun t ht => ?_⟩
  rw [mass_pair] at h1 h2 ⊢
  rw [pair_combine]
  have h4 := mul_le_mul_of_nonneg_left h3 ht
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
