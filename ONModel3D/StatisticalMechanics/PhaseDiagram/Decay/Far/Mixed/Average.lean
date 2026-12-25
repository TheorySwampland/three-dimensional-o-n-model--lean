module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Count

/-! The average mass of two double labels from its first three orders in a second outer window,
replica/reserve.md. The outer window `W` of the scale `n` is added to a smooth window `U m` which
depends on the inner scale only. The orders zero, one and two contain at most two far legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Finset MeasureTheory
open Duration (Window unit unit_nonneg)
open Ratio (relative relative_pos)
open Ratio.Far (seed seed_nonneg sum_seed)
open Combine (IsShell)
open Backward (Paired)
open Backward.Double (Average pair_le)
open Decay.Graph.State (mass)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β a b C : ℝ}

/-- Nonnegative quartics below `(1 + t) ^ 4` whose first three coefficients are as large as
possible on average have a large last coefficient on average. -/
theorem average_rigid {ι : Type*} (S : Finset ι) {w : ι → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p)
    (h1 : ∑ p ∈ S, w p = 1) {f : ι → ℕ → ℝ} (h0 : ∀ p ∈ S, ∀ n, 0 ≤ f p n)
    (hr : ∀ p ∈ S, 0 ≤ lack (f p) ∧ f p 0 - 4 * √(lack (f p)) ≤ f p 4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : ∀ p ∈ S, ∀ t : ℝ, 0 ≤ t → ∑ n ∈ range 5, t ^ n * f p n ≤ (1 + ε) * (1 + t) ^ 4)
    (l0 : 1 - ε ≤ ∑ p ∈ S, w p * f p 0)
    (l2 : 6 - ε ≤ ∑ p ∈ S, w p * f p 2) :
    1 - ε - 4 * √(1500 * √ε) ≤ ∑ p ∈ S, w p * f p 4 := by
  set t := √ε with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hε
  have ht2 : t ^ 2 = ε := Real.sq_sqrt hε.le
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hε1
  -- the bound of one defect
  have key (p : ι) (hp : p ∈ S) : lack (f p) ≤
      12 - 2 * f p 2 + 160 * ε + 800 * t + (34 / t + 200) * (1 + ε - f p 0) := by
    have g (s : ℝ) (hs : 0 ≤ s) : f p 0 + s * f p 1 + s ^ 2 * f p 2 + s ^ 3 * f p 3 + s ^ 4 * f p 4 ≤
        (1 + ε) * (1 + s) ^ 4 := by
      have := hu p hp s hs
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, one_mul, pow_one] at this
      exact this
    have n0 := h0 p hp 0
    have n1 := h0 p hp 1
    have n2 := h0 p hp 2
    have n3 := h0 p hp 3
    have n4 := h0 p hp 4
    have g0 := g 0 le_rfl
    have g1 := g 1 zero_le_one
    norm_num at g0 g1
    set β := 1 + ε - f p 0 with hβ
    have hβ0 : 0 ≤ β := by linarith
    have b1 : f p 1 ≤ 32 := by linarith
    have b2 : f p 2 ≤ 32 := by linarith
    have e1 : f p 1 ≤ 4 + 4 * ε + 22 * t + β / t := by
      have g2 := g t ht0.le
      have g3 : t * f p 1 ≤ β + (1 + ε) * (4 * t + 11 * t ^ 2) := by
        have c1 : 0 ≤ t ^ 2 * f p 2 := by positivity
        have c2 : 0 ≤ t ^ 3 * f p 3 := by positivity
        have c3 : 0 ≤ t ^ 4 * f p 4 := by positivity
        have c4 : (1 + t) ^ 4 ≤ 1 + (4 * t + 11 * t ^ 2) := by
          nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1),
            mul_nonneg (mul_nonneg (sq_nonneg t) ht0.le) (sub_nonneg.mpr ht1)]
        have c5 := mul_le_mul_of_nonneg_left c4 (by linarith : 0 ≤ 1 + ε)
        rw [hβ]; linarith
      have e : 4 + 4 * ε + 22 * t + β / t = (β + (4 * t + 4 * ε * t + 22 * t ^ 2)) / t := by
        field_simp; ring
      rw [e, le_div_iff₀ ht0, mul_comm]
      refine g3.trans ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hε1) (sq_nonneg t)]
    have hβt : 0 ≤ β / t := by positivity
    -- the square of the first coefficient
    have q1 : f p 1 ^ 2 ≤ 4 * f p 1 + 32 * (4 * ε + 22 * t + β / t) := by
      nlinarith [mul_nonneg n1 (by positivity : 0 ≤ 4 * ε + 22 * t + β / t),
        mul_nonneg (sub_nonneg.mpr b1) (by positivity : 0 ≤ 4 * ε + 22 * t + β / t),
        mul_nonneg n1 (sub_nonneg.mpr e1)]
    have e0 : f p 0 = 1 + ε - β := by rw [hβ]; ring
    have q2 : β * f p 1 ≤ 32 * β := by nlinarith
    have q3 : β * f p 2 ≤ 32 * β := by nlinarith
    have q4 : f p 0 ^ 2 ≤ 1 + 3 * ε := by nlinarith
    have q5 : 0 ≤ ε * f p 1 := by positivity
    have q6 : 0 ≤ ε * f p 2 := by positivity
    have e34 : (34 / t + 200) * β = 34 * (β / t) + 200 * β := by ring
    rw [lack, e34]
    have r1 : 2 * f p 0 * f p 1 = 2 * f p 1 + 2 * (ε * f p 1) - 2 * (β * f p 1) := by rw [e0]; ring
    have r2 : 2 * f p 0 * f p 2 = 2 * f p 2 + 2 * (ε * f p 2) - 2 * (β * f p 2) := by rw [e0]; ring
    rw [r1, r2]
    linarith
  -- the average defect
  have hl : ∑ p ∈ S, w p * lack (f p) ≤ 1500 * t := by
    calc _ ≤ ∑ p ∈ S, w p * (12 - 2 * f p 2 + 160 * ε + 800 * t + (34 / t + 200) * (1 + ε - f p 0)) :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hw p hp)
      _ = (12 + 160 * ε + 800 * t + (34 / t + 200) * (1 + ε)) * ∑ p ∈ S, w p -
            2 * ∑ p ∈ S, w p * f p 2 - (34 / t + 200) * ∑ p ∈ S, w p * f p 0 := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun p _ => by ring
      _ ≤ _ := by
          rw [h1]
          have c1 : 0 ≤ 34 / t + 200 := by positivity
          have c2 := mul_le_mul_of_nonneg_left l0 c1
          have c3 : 34 / t * (2 * ε) = 68 * t := by rw [← ht2]; field_simp; ring
          have c4 : ε ≤ t := by rw [← ht2]; nlinarith
          nlinarith
  have hsq : ∑ p ∈ S, w p * √(lack (f p)) ≤ √(1500 * t) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h2 := sum_mul_sq_le_sq_mul_sq S (fun p => √(w p)) fun p => √(w p) * √(lack (f p))
    have e1 : ∑ p ∈ S, √(w p) * (√(w p) * √(lack (f p))) = ∑ p ∈ S, w p * √(lack (f p)) :=
      sum_congr rfl fun p hp => by rw [← mul_assoc, Real.mul_self_sqrt (hw p hp)]
    have e2 : ∑ p ∈ S, √(w p) ^ 2 = 1 := by
      rw [← h1]; exact sum_congr rfl fun p hp => Real.sq_sqrt (hw p hp)
    have e3 : ∑ p ∈ S, (√(w p) * √(lack (f p))) ^ 2 = ∑ p ∈ S, w p * lack (f p) :=
      sum_congr rfl fun p hp => by rw [mul_pow, Real.sq_sqrt (hw p hp), Real.sq_sqrt (hr p hp).1]
    rw [e1, e2, one_mul, e3] at h2
    exact h2.trans hl
  have h5 := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hr p hp).2 (hw p hp)
  have e5 : ∑ p ∈ S, w p * (f p 0 - 4 * √(lack (f p))) =
      ∑ p ∈ S, w p * f p 0 - 4 * ∑ p ∈ S, w p * √(lack (f p)) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [e5] at h5
  linarith

/-- The four labels of two sites. -/
def pair (y y' : Site) : Multiset Window := {unit y, unit y, unit y', unit y'}

/-- The mass of one double label is at most the one of independent legs, up to the relative
error `ε`, for the outer window and for its combinations with the smooth window. -/
def Above (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C ε : ℝ)
    (U : ℕ → Window) : Prop :=
  Paired i j ν fun m n => ∀ W, IsShell i j ν a b C (2 ^ n) W → ∀ y ∈ box (2 ^ m),
    mass i j ν W {unit y, unit y} ≤ (1 + ε) * relative i j ν m ∧
      ∀ t : ℝ, 0 ≤ t → mass i j ν (U m + t • W) {unit y, unit y} ≤
        (1 + ε) * relative i j ν m * (1 + t) ^ 2

/-- The lower bound of the average of the order `k`, with `k` far legs, up to the error `ε`. -/
def Lower (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C ε : ℝ)
    (U : ℕ → Window) (k : ℕ) : Prop :=
  Paired i j ν fun m n => ∀ W, IsShell i j ν a b C (2 ^ n) W →
    ((4).choose k - ε) * relative i j ν m ^ 2 ≤ ∑ y ∈ box (2 ^ m), ∑ y' ∈ box (2 ^ m),
      seed (2 ^ m) y * seed (2 ^ m) y' * share i j ν (pair y y') (U m) W k

/-- Smooth windows of the inner scale for which the first orders are those of independent
legs. Only the order two contains two far legs. -/
def Leading (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℕ → Window, (∀ m, 0 ≤ U m) ∧ Above i j ν a b C ε U ∧
    Lower i j ν a b C ε U 0 ∧ Lower i j ν a b C ε U 2

theorem average_of_leading (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hL : Leading i j ν a b C) : Average i j ν a b C := by
  intro ε₀ hε₀
  -- the loss of the rigidity
  obtain ⟨e, he, he1, hloss⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ (1 + e) - (1 - e - 4 * √(1500 * √e)) < ε₀ := by
    have hc : Continuous fun e : ℝ => (1 + e) - (1 - e - 4 * √(1500 * √e)) := by fun_prop
    have ht := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hε₀))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp ht
    refine ⟨min (r / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, hb ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) one_pos)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨U, hU, hA, h0, h2⟩ := hL _ he3
  obtain ⟨δ, hδ, κ, hκ, M, n₀, hall⟩ := (hA.and h0).and h2
  refine ⟨δ, hδ, κ, hκ, M, n₀, fun m hm n hn hs hu W hW => ?_⟩
  obtain ⟨⟨hA, h0⟩, h2⟩ := hall m hm n hn hs hu
  have hA := hA W hW
  have h0 := h0 W hW
  have h2 := h2 W hW
  set u := relative i j ν m
  have hu0 : 0 < u := relative_pos h hij m
  set B := box (2 ^ m)
  let s := seed (2 ^ m)
  have hs0 (y : Site) : 0 ≤ s y := seed_nonneg _ y
  have hs1 : ∑ y ∈ B, s y = 1 := sum_seed subset_rfl
  let w (p : Site × Site) : ℝ := s p.1 * s p.2
  let f (p : Site × Site) (k : ℕ) : ℝ := share i j ν (pair p.1 p.2) (U m) W k / u ^ 2
  have hP (y y' : Site) : ∀ g ∈ pair y y', 0 ≤ g := by
    simp [pair, unit_nonneg]
  have hc (y y' : Site) : (pair y y').card = 4 := rfl
  have hsum (k : ℕ) : ∑ p ∈ B ×ˢ B, w p * f p k = (∑ y ∈ B, ∑ y' ∈ B, s y * s y' *
      share i j ν (pair y y') (U m) W k) / u ^ 2 := by
    rw [sum_product, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun y' _ => by simp only [w, f]; ring
  have hlow (k : ℕ) {c : ℝ} (h : c * u ^ 2 ≤ ∑ y ∈ B, ∑ y' ∈ B, s y * s y' *
      share i j ν (pair y y') (U m) W k) : c ≤ ∑ p ∈ B ×ˢ B, w p * f p k := by
    rw [hsum, le_div_iff₀ (by positivity)]; exact h
  have hmain := average_rigid (B ×ˢ B) (w := w) (f := f) (ε := e)
    (fun p _ => mul_nonneg (hs0 _) (hs0 _))
    (by
      have e1 : ∑ p ∈ B ×ˢ B, w p = (∑ y ∈ B, s y) * ∑ y ∈ B, s y := by
        rw [sum_product, sum_mul_sum]
      rw [e1, hs1, one_mul])
    (fun p _ k => div_nonneg (share_nonneg h hij (hP _ _) (hU m) hW.nonneg k) (by positivity))
    (fun p _ => by
      obtain ⟨g1, g2⟩ := share_rigid h hij (hc p.1 p.2) (hP _ _) (hU m) hW.nonneg
      have e1 : lack (f p) = lack (share i j ν (pair p.1 p.2) (U m) W) / (u ^ 2) ^ 2 := by
        simp only [lack, f]; field_simp
      rw [e1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
      refine ⟨by positivity, ?_⟩
      simp only [f]
      rw [← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right g2 (by positivity))
    he he1
    (fun p hp t ht => by
      obtain ⟨hy, hy'⟩ := mem_product.mp hp
      have g1 := (hA p.1 hy).2 t ht
      have g2 := (hA p.2 hy').2 t ht
      have g3 := pair_le h hij (W := U m + t • W) (add_nonneg (hU m) (smul_nonneg ht hW.nonneg)) p.1 p.2
      have g0 : 0 ≤ mass i j ν (U m + t • W) {unit p.1, unit p.1} := by
        refine div_nonneg (Duration.windowed_nonneg h hij (by simp [unit_nonneg]) fun g hg => ?_)
          (Nat.cast_nonneg _)
        exact Multiset.eq_of_mem_replicate hg ▸ add_nonneg (hU m) (smul_nonneg ht hW.nonneg)
      have g0' : 0 ≤ mass i j ν (U m + t • W) {unit p.2, unit p.2} := by
        refine div_nonneg (Duration.windowed_nonneg h hij (by simp [unit_nonneg]) fun g hg => ?_)
          (Nat.cast_nonneg _)
        exact Multiset.eq_of_mem_replicate hg ▸ add_nonneg (hU m) (smul_nonneg ht hW.nonneg)
      have g4 : ∑ k ∈ range 5, t ^ k * f p k = mass i j ν (U m + t • W) (pair p.1 p.2) / u ^ 2 := by
        rw [share_sum (hc _ _), sum_div]
        exact sum_congr rfl fun k _ => by simp only [f]; ring
      rw [g4, div_le_iff₀ (by positivity)]
      refine (g3.trans (mul_le_mul g1 g2 g0' (by positivity))).trans ?_
      have g5 : (1 + e / 3) ^ 2 ≤ 1 + e := by nlinarith
      calc _ = (1 + e / 3) ^ 2 * ((1 + t) ^ 4 * u ^ 2) := by ring
        _ ≤ (1 + e) * ((1 + t) ^ 4 * u ^ 2) := mul_le_mul_of_nonneg_right g5 (by positivity)
        _ = _ := by ring)
    (hlow 0 (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h0
      norm_num; linarith))
    (hlow 2 (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2
      have : ((4).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
      rw [this]; linarith))
  rw [hsum 4, le_div_iff₀ (by positivity)] at hmain
  have hW1 : ∑ y ∈ B, s y * mass i j ν W {unit y, unit y} ≤ (1 + e / 3) * u := by
    calc _ ≤ ∑ y ∈ B, s y * ((1 + e / 3) * u) :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hA y hy).1 (hs0 y)
      _ = _ := by rw [← sum_mul, hs1, one_mul]
  have hW0 : 0 ≤ ∑ y ∈ B, s y * mass i j ν W {unit y, unit y} := by
    refine sum_nonneg fun y _ => mul_nonneg (hs0 y) (div_nonneg (Duration.windowed_nonneg h hij
      (by simp [unit_nonneg]) fun g hg => ?_) (Nat.cast_nonneg _))
    exact Multiset.eq_of_mem_replicate hg ▸ hW.nonneg
  have hsq := pow_le_pow_left₀ hW0 hW1 2
  have e4 : ∑ y ∈ B, ∑ y' ∈ B, s y * s y' * share i j ν (pair y y') (U m) W 4 =
      ∑ y ∈ B, ∑ y' ∈ B, s y * s y' * mass i j ν W {unit y, unit y, unit y', unit y'} :=
    sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by rw [share_four (hc y y')]; rfl
  rw [e4] at hmain
  have g5 : ((1 + e / 3) * u) ^ 2 ≤ (1 + e) * u ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have g6 := mul_le_mul_of_nonneg_right hloss.le (by positivity : 0 ≤ u ^ 2)
  change (∑ y ∈ B, s y * mass i j ν W {unit y, unit y}) ^ 2 - ∑ y ∈ B, ∑ y' ∈ B, s y * s y' *
    mass i j ν W {unit y, unit y, unit y', unit y'} ≤ ε₀ * u ^ 2
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
