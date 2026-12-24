module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The square sum of the mean local jumps of a monotone function of the random
set, continuity/plane-stiffness.md, (6). The weighted Cauchy inequality separates
the probability to be near a site from the increments of the function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset MeasureTheory
open scoped Classical
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {J M n : ℕ} {T ω : ℝ} {x : Site} {W : Finset Site → ℝ}

/-- The constant of the budget. -/
def jumpCost : ℝ := 36 * 20 * slopeCost * 153728 ^ 3 * 1408

theorem jumpCost_nonneg : 0 ≤ jumpCost := by
  have := slopeCost_pos
  unfold jumpCost
  positivity

theorem sum_geometric_exp_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k:ℝ) * Real.exp (-144 * k) ≤ 2 := by
  have h (k : ℕ) : (k:ℝ) * Real.exp (-144 * k) ≤ (1 / 2) ^ k := by
    have h1 : (k:ℝ) ≤ Real.exp k := by linarith only [Real.add_one_le_exp (k:ℝ)]
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    calc
      _ ≤ Real.exp (k * -1) := Real.exp_le_exp.mpr (by
        linarith only [Nat.cast_nonneg (α := ℝ) k])
      _ = Real.exp (-1) ^ k := Real.exp_natCast_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h2 k
  refine (Finset.sum_le_sum fun k _ => h k).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (t := range (K + 1)) (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_Icc.mp hk).2)) fun k _ _ => by positivity).trans (sum_geometric_two_le _))

/-- The mean jump at one site. -/
theorem jump_sq_le (hroom : HasRoom J n T) (hW : IsIncreasing M n W) (j : Fin (J + 1))
    (hx : x ∈ box (2 * M)) :
    jump M (weight J M n T) W x (2 * 2 ^ (j : ℕ)) ^ 2 ≤ ((joint J M n T).real Set.univ)⁻¹ ^ 2 *
      (20 * slopeCost * (2 ^ (j : ℕ)) ^ 4 *
        ∑ k ∈ Icc 1 (⌈T⌉₊ + 1), Real.exp (-1200 * k) * meanSwell n W j k (key j x hx)) := by
  let r := 2 * 2 ^ (j : ℕ)
  let κ (p : ℝ × (Label J M → ℝ)) : ℝ := steep p.2 x (r + 1)
  let D (S : Finset Site) : ℝ := √(W (S ∪ cell x r) - W (S \ cell x r))
  let U (S : Finset Site) : ℝ := if IsNear S x r then 1 else 0
  let V (S : Finset Site) : ℝ := if IsNear S x r then D S else 0
  let f (p : ℝ × (Label J M → ℝ)) : ℝ := U (carve n p.1 p.2) * Real.exp (600 * κ p)
  let g (p : ℝ × (Label J M → ℝ)) : ℝ := V (carve n p.1 p.2) * Real.exp (-600 * κ p)
  have hf (p : ℝ × (Label J M → ℝ)) : f p ^ 2 = if IsNear (carve n p.1 p.2) x r then
      Real.exp (1200 * κ p) else 0 := by
    simp only [f, U]
    split_ifs
    · rw [one_mul, sq, ← Real.exp_add]
      ring_nf
    · ring
  have hg (p : ℝ × (Label J M → ℝ)) : g p ^ 2 = if IsNear (carve n p.1 p.2) x r then
      Real.exp (-1200 * κ p) * D (carve n p.1 p.2) ^ 2 else 0 := by
    simp only [g, V]
    split_ifs
    · rw [mul_pow, mul_comm, sq (Real.exp _), ← Real.exp_add]
      ring_nf
    · ring
  have hfg (p : ℝ × (Label J M → ℝ)) : f p * g p = V (carve n p.1 p.2) := by
    simp only [f, g, U, V]
    split_ifs
    · rw [one_mul, mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    · ring
  have hκ0 (p : ℝ × (Label J M → ℝ)) : 0 ≤ κ p := Nat.cast_nonneg _
  have hif : Integrable (fun p => f p ^ 2) (joint J M n T) := by
    refine Integrable.of_bound (((measurable_carve U).mul (measurable_slope x (r + 1) 600)).pow_const
      2).aestronglyMeasurable (Real.exp (1200 * ((⌈T⌉₊ + 1 : ℕ) : ℝ))) ?_
    filter_upwards [ae_joint J M n T] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), hf]
    split_ifs
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (steep_le hroom.1 hp.2 x _)) (by norm_num))
    · exact Real.exp_nonneg _
  have hig : Integrable (fun p => g p ^ 2) (joint J M n T) := by
    refine Integrable.of_bound (((measurable_carve V).mul
      (measurable_slope x (r + 1) (-600))).pow_const 2).aestronglyMeasurable
        ((∑ S ∈ (box M).powerset, |V S|) ^ 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
      (abs_reading_le V p)
    linarith only [hκ0 p]
  have h1 : jump M (weight J M n T) W x r =
      ((joint J M n T).real Set.univ)⁻¹ * ∫ p, f p * g p ∂joint J M n T := by
    simp only [hfg]
    exact sum_weight_mul J M n T V
  have h2 := abs_integral_mul_le_sqrt hif hig
  have h3 := integral_near_le (M := M) hroom j x
  have h4 := integral_increment_le (j := j) hW hroom hx
  have hA : 0 ≤ ∫ p, f p ^ 2 ∂joint J M n T := integral_nonneg fun p => sq_nonneg _
  have hB : 0 ≤ ∫ p, g p ^ 2 ∂joint J M n T := integral_nonneg fun p => sq_nonneg _
  have h5 : (∫ p, f p * g p ∂joint J M n T) ^ 2 ≤
      (∫ p, f p ^ 2 ∂joint J M n T) * ∫ p, g p ^ 2 ∂joint J M n T := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  change jump M (weight J M n T) W x r ^ 2 ≤ _
  rw [h1, mul_pow]
  refine mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul ?_ ?_ hB ?_)) (sq_nonneg _)
  · simp only [hf]
    exact h3
  · simp only [hg]
    exact h4
  · have := slopeCost_pos
    positivity

/-- The square sum of the mean jumps. -/
theorem sum_jump_le (hroom : HasRoom J n T) (hn : 0 < n)
    (hT : 1 / 2 ≤ (noise (width (J := J) (M := M))).real (calm J M T))
    (hW : IsIncreasing M n W) (hω : W (outer M) - W (inner M n) ≤ ω) (j : Fin (J + 1)) :
    ∑ x ∈ box (2 * M), jump M (weight J M n T) W x (2 * 2 ^ (j : ℕ)) ^ 2 ≤
      jumpCost * (2 ^ (j : ℕ)) ^ 11 * ω / n ^ 2 := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hω0 : 0 ≤ ω := (sub_nonneg.mpr (hW _ _ subset_rfl (inner_subset_outer M n)
    subset_rfl)).trans hω
  let l : ℝ := 2 ^ (j : ℕ)
  have hl : 0 ≤ l := by positivity
  let m := ((joint J M n T).real Set.univ)⁻¹
  have hm : m ^ 2 ≤ 36 / n ^ 2 := by
    have h1 : m ≤ 6 / n := by
      refine (inv_anti₀ (by positivity) (mass_joint hn hT)).trans_eq ?_
      rw [inv_div]
    refine (pow_le_pow_left₀ (inv_nonneg.mpr measureReal_nonneg) h1 2).trans_eq ?_
    rw [div_pow]
    norm_num
  have hmesh : ((2 * mesh j : ℕ) : ℝ) ^ 3 = 153728 ^ 3 * l ^ 6 := by
    have : (4:ℝ) ^ (j : ℕ) = l * l := by
      simp only [l]
      rw [← mul_pow]
      norm_num
    unfold mesh
    push_cast
    rw [this]
    ring
  let B (k : ℕ) (a : Label J M) : ℝ := Real.exp (-1200 * k) * meanSwell n W j k a
  have hB (k : ℕ) (a : Label J M) : 0 ≤ B k a :=
    mul_nonneg (Real.exp_nonneg _) (meanSwell_nonneg hW a)
  have hsum : ∑ x : ↥(box (2 * M)), ∑ k ∈ Icc 1 (⌈T⌉₊ + 1), B k (key j x.val x.property) ≤
      153728 ^ 3 * 1408 * l ^ 7 * ω := by
    rw [Finset.sum_comm]
    have hk (k : ℕ) : ∑ x : ↥(box (2 * M)), B k (key j x.val x.property) ≤
        153728 ^ 3 * 704 * l ^ 7 * ω * (k * Real.exp (-144 * k)) := by
      refine (sum_key_le (B k) (hB k) j).trans ?_
      rw [hmesh, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_meanSwell_le hW hω j k)
        (Real.exp_nonneg _)) (by positivity)).trans_eq ?_
      rw [show -144 * (k:ℝ) = -1200 * k + 1056 * k by ring, Real.exp_add]
      simp only [l]
      ring
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_geometric_exp_le _) (by positivity)).trans_eq ?_
    ring
  have hs := slopeCost_pos
  rw [← Finset.sum_coe_sort (box (2 * M))
    fun x => jump M (weight J M n T) W x (2 * 2 ^ (j : ℕ)) ^ 2]
  refine (Finset.sum_le_sum fun x _ => jump_sq_le hroom hW j x.property).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul hm (mul_le_mul_of_nonneg_left hsum (by positivity)) (mul_nonneg
    (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ => hB k _))
      (by positivity)).trans_eq ?_
  unfold jumpCost
  simp only [l]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
