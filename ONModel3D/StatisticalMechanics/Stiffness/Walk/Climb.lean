module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ladder
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Rung
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The mean value of a function below the equation of the paths at one site. A higher
power on the retained set and a higher power of the loss pay for it, with weights
which decay faster than every power of the distance,
continuity/scalar-variance/potential.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory Filter
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open Retain (kept IsStationary HasRetainedSet stretch stretch_pos stretch_half summable_stretch)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal Classical Topology

variable {N : ℕ+} {β t C c ρ K : ℝ} {E : Axes N} {x y : Site}
  {S B : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)} {V : State N → ℝ≥0∞}
  {R : State N → ℝ≥0∞} {W r : Site → SpinConfiguration N → ℝ}

/-- The higher powers at one site which pay for the paths. -/
def bill (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (t ρ : ℝ)
    (V R : State N → ℝ≥0∞) (y : Site) : ℝ≥0∞ :=
  ∫⁻ η, (home β E t).indicator (fun w => V w ^ ρ) (y, η) ∂(shade E ν).toMeasure +
    ∫⁻ η, ENNReal.ofReal (speed β E y η) * R (y, η) ^ ρ ∂(shade E ν).toMeasure

/-- The visits in one box are paid by the bills in a larger box. -/
theorem Walks.tour_le_bill (h : Walks β E ν) (hs : IsStationary β E t) (hSB : S ⊆ B)
    (hadj : ∀ y ∈ S, adjacent y ⊆ B) (hx : x ∈ S) (hV : Measurable V) (hR : Measurable R)
    {b : ℝ} (hB : (B.card : ℝ) ≤ b) (hb : 1 ≤ b) {B' : Finset Site} (hBB : B ⊆ B') :
    tour h.nonneg E ν hs S x (gather h.nonneg E t (fun w => V w ^ ρ) fun w => R w ^ ρ) ≤
      ENNReal.ofReal (cost β * b) * ∑ y ∈ B', bill β E ν t ρ V R y := by
  obtain ⟨h1, h2⟩ := factors_le h.nonneg hB hb
  refine (h.tour_le hs hSB hadj hx (hV.pow_const ρ) (hR.pow_const ρ)).trans ?_
  refine (add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left h2 _)).trans ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_right (Finset.sum_le_sum_of_subset hBB) _

/-- The step of the box of radius d in terms of the weight. -/
theorem Walks.tour_succ_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hV : Measurable V) (hR : Measurable R) (hρ : 1 < ρ) (x : Site)
    (d : ℕ) : tour h.nonneg E ν hs (move x (box (d + 1))) x (gather h.nonneg E t V R) ≤
      tour h.nonneg E ν hs (move x (box d)) x (gather h.nonneg E t V R) +
        ENNReal.ofReal (rung β C c ρ d) *
          (1 + ∑ y ∈ move x (box (d + 2)), bill β E ν t ρ V R y) := by
  let a := c / 2 * (d:ℝ) ^ (1/4 : ℝ)
  have hτ : 0 < Real.exp a := Real.exp_pos _
  have hc1 := card_le_size x (show d + 1 ≤ d + 2 by omega)
  have hc2 := card_le_size x (le_refl (d + 2))
  have hz := one_le_size d
  have hz0 := zero_le_one.trans hz
  have hk := cost_pos hβ.le
  have he : Real.exp a * stretch c d = stretch (c / 2) d := by
    rw [stretch_half, ← mul_assoc, stretch, ← Real.exp_add]
    simp [a]
  have hes := stretch_pos c d
  refine (h.tour_step hβ hi hs hb (ball_mono x d.le_succ) (center_mem x d) (l := d)
    (fun y _ hy => dist_of_notMem hy) hV hR (ENNReal.ofReal_pos.mpr hτ).ne'
      ENNReal.ofReal_ne_top hρ).trans (add_le_add le_rfl ?_)
  rw [rung, ENNReal.ofReal_add (mul_nonneg (by positivity) (stretch_pos _ _).le)
    (mul_nonneg (by positivity) (stretch_pos _ _).le), add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (le_mul_of_one_le_right zero_le le_self_add)
    have h1 : 3 * cost β * |C| * size d ^ 3 * stretch (c / 2) d = Real.exp a * (3 * size d) *
        (size d * (cost β * size d * (|C| * stretch c d))) := by
      rw [← he]
      ring
    have h2 : ENNReal.ofReal (Real.exp a * (3 * size d) *
        (size d * (cost β * size d * (|C| * stretch c d)))) = ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (3 * size d) * (ENNReal.ofReal (size d) *
            (ENNReal.ofReal (cost β * size d) * ENNReal.ofReal (|C| * stretch c d))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_mul hz0,
        ENNReal.ofReal_mul (show 0 ≤ cost β * size d by positivity)]
    rw [h1, h2]
    refine mul_le_mul' (mul_le_mul_right (span_le hc1 hz) _) (mul_le_mul' ?_
      (mul_le_mul' (factors_le hβ.le hc1 hz).1 (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C) hes.le))))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hc1
  · have h1 : ENNReal.ofReal (Real.exp a) ^ (1 - ρ) =
        ENNReal.ofReal (stretch ((ρ - 1) * (c / 2)) d) := by
      rw [ENNReal.ofReal_rpow_of_pos hτ, ← Real.exp_mul, stretch]
      exact congrArg (fun u => ENNReal.ofReal (Real.exp u)) (by ring)
    rw [h1, mul_comm (cost β * size d), ENNReal.ofReal_mul (stretch_pos _ _).le, mul_assoc]
    refine mul_le_mul_right ((h.tour_le_bill hs (ball_mono x (d + 1).le_succ)
      (adjacent_ball x (d + 1)) (center_mem x _) hV hR hc2 hz subset_rfl).trans ?_) _
    exact mul_le_mul_right le_add_self _

/-- The mean value at one site is paid by the bills in all boxes. -/
theorem Walks.value_le_bills (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : IsStationary β E t)
    (hb : Blocks β E ν t C c) (hc : 0 < c) (hρ : 1 < ρ)
    (hbel : ∀ y, Below β E W r y) (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y))
    (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η) (hK : ∀ y η, W y η ≤ K) (x : Site) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η) ∂(shade E ν).toMeasure ≤
      ∑' d : ℕ, ENNReal.ofReal (rungs β C c ρ d) *
        (1 + ∑ y ∈ move x (box (d + 2)), bill β E ν t ρ (value W) (value r) y) := by
  have hV := measurable_value hW
  have hR := measurable_value hr
  let X (d : ℕ) := 1 + ∑ y ∈ move x (box (d + 2)), bill β E ν t ρ (value W) (value r) y
  let Y := gather h.nonneg E t (value W) (value r)
  let T (d : ℕ) := tour h.nonneg E ν hs (move x (box d)) x Y
  have hk := cost_pos hβ.le
  have hz0 := zero_le_one.trans (one_le_size 0)
  have hhome : ∫⁻ η, (home β E t).indicator (value W) (x, η) ∂(shade E ν).toMeasure ≤ X 0 := by
    refine le_trans (b := ∫⁻ η, (1 + (home β E t).indicator (fun w => value W w ^ ρ) (x, η))
      ∂(shade E ν).toMeasure) (lintegral_mono fun η => ?_) ?_
    · by_cases hw : (x, η) ∈ home β E t
      · simp only [indicator_of_mem hw]
        simpa using le_add_rpow one_ne_zero ENNReal.one_ne_top hρ (value W (x, η))
      · simp only [indicator_of_notMem hw]
        exact zero_le
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      refine add_le_add le_rfl (le_trans le_self_add (Finset.single_le_sum
        (f := bill β E ν t ρ (value W) (value r)) (fun _ _ => zero_le) (center_mem x _)))
  have hbase : T 0 ≤ ENNReal.ofReal (3 * size 0 + cost β * size 0) * X 0 := by
    have hYρ := measurable_gather h.nonneg hs (hV.pow_const ρ) (hR.pow_const ρ)
    have hA := measurableSet_free hs (move x (box 0))
    have h1 : T 0 ≤ span (move x (box 0)) + tour h.nonneg E ν hs (move x (box 0)) x
        (gather h.nonneg E t (fun w => value W w ^ ρ) fun w => value r w ^ ρ) := by
      have h2 : ∫⁻ _, span (move x (box 0)) ∂(shade E ν).toMeasure = span (move x (box 0)) := by
        rw [lintegral_const, measure_univ, mul_one]
      rw [tour, ← h2, ← lintegral_add_left measurable_const]
      refine lintegral_mono fun η => ?_
      have h3 := green_gather_le h.nonneg hs hV hR one_ne_zero ENNReal.one_ne_top hρ
        (S := move x (box 0)) (z := (x, η)) (center_mem x 0)
      simp only [ENNReal.one_rpow, one_mul, mul_one] at h3
      refine (mul_le_mul_right h3 _).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left zero_le (start_le_one h.nonneg E _ x η)) le_rfl
    refine h1.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    refine add_le_add ((span_le (card_le_size x (Nat.zero_le _)) (one_le_size 0)).trans
      (le_mul_of_one_le_right zero_le le_self_add)) ?_
    exact (h.tour_le_bill hs (ball_mono x (Nat.zero_le 1)) (adjacent_ball x 0) (center_mem x 0) hV
      hR (card_le_size x (show 1 ≤ 0 + 2 by omega)) (one_le_size 0)
        (ball_mono x (show 1 ≤ 0 + 2 by omega))).trans (mul_le_mul_right le_add_self _)
  have hstep (D : ℕ) : T D ≤ T 0 + ∑ d ∈ Finset.range D, ENNReal.ofReal (rung β C c ρ d) * X d := by
    induction D with
    | zero => simp
    | succ D ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact (h.tour_succ_le hβ hi hs hb hV hR hρ x D).trans (add_le_add ih le_rfl)
  have hrest (D : ℕ) : ∑ y ∈ move x (box (D + 1)) \ move x (box D),
      lost h.nonneg E ν hs (move x (box D)) x y (value W) ≤
        ENNReal.ofReal K * ENNReal.ofReal (rung β C c ρ D) := by
    have hc1 := card_le_size x (show D + 1 ≤ D + 2 by omega)
    have hz := one_le_size D
    have hz1 := zero_le_one.trans hz
    have h1 (y : Site) (hy : y ∈ move x (box (D + 1)) \ move x (box D)) :
        lost h.nonneg E ν hs (move x (box D)) x y (value W) ≤ ENNReal.ofReal K *
          (excess β (move x (box (D + 1))) * ENNReal.ofReal (C * stretch c D)) := by
      have h2 := (lost_mono (ν := ν) (y := y) (F := value W)
        (G := fun w => ENNReal.ofReal K * 1 + 0 * value W w) h.nonneg hs (move x (box D)) x
          fun w _ => by
            rw [mul_one, zero_mul, add_zero]
            exact ENNReal.ofReal_le_ofReal (hK _ _)).trans_eq
              (lost_linear h.nonneg hs _ x y hV _ _)
      rw [zero_mul, add_zero] at h2
      have hy' := Finset.mem_sdiff.mp hy
      exact h2.trans (mul_le_mul_right (h.lost_one_le hβ hi hs hb (ball_mono x D.le_succ)
        (center_mem x _) hy'.1 hy'.2 (dist_of_notMem hy'.2)) _)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, mul_left_comm]
    refine mul_le_mul_right ?_ _
    have h3 : ((move x (box (D + 1)) \ move x (box D)).card : ℝ≥0∞) ≤ ENNReal.ofReal (size D) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr
        (Finset.card_le_card Finset.sdiff_subset)).trans hc1)
    have hsp := stretch_pos c D
    have hsh := stretch_pos (c / 2) D
    have hsl : stretch c D ≤ stretch (c / 2) D := by
      rw [stretch_half]
      exact mul_le_of_le_one_left hsh.le (Retain.stretch_le_one (half_pos hc).le D.cast_nonneg)
    refine (mul_le_mul' h3 (mul_le_mul' (factors_le hβ.le hc1 hz).1 (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) hsp.le)))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hz1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 0 ≤ cost β * size D * stretch ((ρ - 1) * (c / 2)) D :=
      mul_nonneg (by positivity) (stretch_pos _ _).le
    calc _ = cost β * |C| * (size D ^ 2 * stretch c D) := by ring
      _ ≤ cost β * |C| * (size D ^ 3 * stretch (c / 2) D) := by
          have h5 : size D ^ 2 ≤ size D ^ 3 := pow_le_pow_right₀ hz (by norm_num)
          gcongr
      _ ≤ 3 * (cost β * |C| * (size D ^ 3 * stretch (c / 2) D)) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := by
          unfold rung
          linarith
  have hlim : Tendsto (fun D => ENNReal.ofReal K * ENNReal.ofReal (rung β C c ρ D)) atTop
      (𝓝 0) := by
    have h1 := (summable_rung hβ.le C hc hρ 0).tendsto_atTop_zero
    simp only [pow_zero, one_mul] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) (ENNReal.tendsto_ofReal h1)
      (.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.ofReal_zero, mul_zero] at h2
  have hall (D : ℕ) : ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η)
      ∂(shade E ν).toMeasure ≤ ∑' d : ℕ, ENNReal.ofReal (rungs β C c ρ d) * X d +
        ENNReal.ofReal K * ENNReal.ofReal (rung β C c ρ D) := by
    refine (h.value_le_tour hβ hi hs (ball_mono x D.le_succ) (adjacent_ball x D) (center_mem x D)
      (fun y _ => hbel y) hW hr hW0 hr0 hK).trans ?_
    rw [← add_assoc]
    refine add_le_add ?_ (hrest D)
    have h1 : ∑' d : ℕ, ENNReal.ofReal (rungs β C c ρ d) * X d =
        ∑' d : ℕ, ENNReal.ofReal (rung β C c ρ d) * X d +
          ∑' d : ℕ, ENNReal.ofReal (if d = 0 then 2 + 3 * size 0 + cost β * size 0 else 0) *
            X d := by
      rw [← tsum_add]
      refine tsum_congr fun d => ?_
      rw [rungs, ENNReal.ofReal_add (rung_nonneg hβ.le C c ρ d) (by split_ifs <;> positivity),
        add_mul]
    rw [h1]
    have h2 : (2 : ℝ≥0∞) * X 0 + ENNReal.ofReal (3 * size 0 + cost β * size 0) * X 0 ≤
        ∑' d : ℕ, ENNReal.ofReal (if d = 0 then 2 + 3 * size 0 + cost β * size 0 else 0) *
          X d := by
      refine le_trans (le_of_eq ?_) (le_tsum _ 0)
      rw [ite_eq_left rfl, add_assoc, ENNReal.ofReal_add zero_le_two (by positivity),
        ENNReal.ofReal_ofNat, add_mul]
    have h3 := (hstep D).trans (add_le_add hbase (sum_le_tsum _))
    refine (add_le_add hhome h3).trans (le_trans ?_ (add_le_add le_rfl h2))
    have h4 : X 0 ≤ 2 * X 0 := le_mul_of_one_le_left zero_le (by norm_num)
    refine (add_le_add h4 le_rfl).trans (le_of_eq ?_)
    ring
  refine ge_of_tendsto' (tendsto_const_nhds.add hlim |>.trans_eq (by rw [add_zero])) hall

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
