module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Pass

/-! The windows of the fine cells in some coarse cells: the integral with the windows is the
integral over the coarse cells up to the walls, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space slab)
open scoped Classical ENNReal Topology

variable {g₁ g : ℕ} {P : Finset Cell} {x p : Cell} {y : Space}

theorem mem_refine : x ∈ refine_cells g₁ g P ↔
    ∃ p ∈ P, ∀ k, p k * 2 ^ (g - g₁) ≤ x k ∧ x k < p k * 2 ^ (g - g₁) + 2 ^ (g - g₁) := by
  simp only [refine_cells, parts, mem_biUnion, Fintype.mem_piFinset, mem_Ico]

theorem side_split (h : g₁ ≤ g) : side g * 2 ^ (g - g₁) = side g₁ := by
  have h1 : (1 / 2 : ℝ) ^ g = (1 / 2) ^ g₁ * (1 / 2) ^ (g - g₁) := by rw [← pow_add]; congr 1; omega
  rw [side, side, h1, mul_assoc, ← mul_pow]
  norm_num

theorem parts_room (h : g₁ ≤ g) (hx : x ∈ parts g₁ g p) : room g x ⊆ room g₁ p := fun y hy k => by
  have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hx k)
  have h2 : side g * x k ≤ y k ∧ y k ≤ side g * x k + side g := hy k
  have h3 : (p k : ℝ) * 2 ^ (g - g₁) ≤ x k := by exact_mod_cast h1.1
  have h4 : (x k : ℝ) + 1 ≤ p k * 2 ^ (g - g₁) + 2 ^ (g - g₁) := by exact_mod_cast h1.2
  have hs := side_pos g
  have h5 := mul_le_mul_of_nonneg_left h3 hs.le
  have h6 := mul_le_mul_of_nonneg_left h4 hs.le
  have h7 : side g * ((p k : ℝ) * 2 ^ (g - g₁)) = side g₁ * p k := by rw [← side_split h]; ring
  have h8 := side_split h
  constructor
  · linarith [h2.1]
  · have : side g * ((p k : ℝ) * 2 ^ (g - g₁) + 2 ^ (g - g₁)) = side g₁ * p k + side g₁ := by
      rw [mul_add, h7, h8]
    linarith [h2.2]

theorem exists_part (h : g₁ ≤ g) (hy : y ∈ room g₁ p) : ∃ x ∈ parts g₁ g p, y ∈ room g x := by
  have hs := side_pos g
  set n : ℤ := 2 ^ (g - g₁) with hn
  have hn0 : (0 : ℤ) < n := by positivity
  have hnR : (n : ℝ) = 2 ^ (g - g₁) := by push_cast [hn]; rfl
  have h1 (k : Fin 3) : (p k * n : ℝ) ≤ 2 ^ g * y k ∧ 2 ^ g * y k ≤ p k * n + n := by
    have h2 : side g₁ * p k ≤ y k ∧ y k ≤ side g₁ * p k + side g₁ := hy k
    rw [← side_split h, ← scale_mul g (y k), ← hnR] at h2
    constructor
    · refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h2.1) hs; ring
    · refine le_of_mul_le_mul_left (h2.2.trans (le_of_eq ?_)) hs; ring
  refine ⟨fun k => min ⌊2 ^ g * y k⌋ (p k * n + n - 1), ?_, fun k => ?_⟩
  · refine Fintype.mem_piFinset.mpr fun k => mem_Ico.mpr ⟨le_min ?_ ?_, ?_⟩
    · exact Int.le_floor.mpr (by push_cast [hn] at h1 ⊢; exact (h1 k).1)
    · linarith
    · exact (min_le_right _ _).trans_lt (by linarith)
  · have h2 : ((min ⌊2 ^ g * y k⌋ (p k * n + n - 1) : ℤ) : ℝ) ≤ 2 ^ g * y k :=
      le_trans (by exact_mod_cast min_le_left _ _) (Int.floor_le _)
    have h3 : 2 ^ g * y k ≤ ((min ⌊2 ^ g * y k⌋ (p k * n + n - 1) : ℤ) : ℝ) + 1 := by
      rcases min_cases ⌊2 ^ g * y k⌋ (p k * n + n - 1) with ⟨h4, _⟩ | ⟨h4, _⟩
      · rw [h4]; exact (Int.lt_floor_add_one _).le
      · rw [h4]; push_cast; linarith [(h1 k).2]
    have h4 := mul_le_mul_of_nonneg_left h2 hs.le
    have h5 := mul_le_mul_of_nonneg_left h3 hs.le
    rw [scale_mul] at h4 h5
    exact ⟨h4, h5.trans_eq (by ring)⟩

theorem card_parts (g₁ g : ℕ) (p : Cell) : ((parts g₁ g p).card : ℝ) = (2 ^ (g - g₁)) ^ 3 := by
  rw [parts, Fintype.card_piFinset, Fin.prod_univ_three]
  simp only [Int.card_Ico, add_sub_cancel_left]
  have : ((2 : ℤ) ^ (g - g₁)).toNat = 2 ^ (g - g₁) := by
    have h : ((2 : ℤ) ^ (g - g₁)) = ((2 ^ (g - g₁) : ℕ) : ℤ) := by push_cast; rfl
    rw [h, Int.toNat_natCast]
  rw [this]
  push_cast
  ring

theorem parts_disjoint {p p' : Cell} (hp : p ≠ p') : Disjoint (parts g₁ g p) (parts g₁ g p') := by
  refine disjoint_left.mpr fun x hx hx' => hp (funext fun k => ?_)
  have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hx k)
  have h2 := mem_Ico.mp (Fintype.mem_piFinset.mp hx' k)
  have hn0 : (0 : ℤ) < 2 ^ (g - g₁) := by positivity
  have h3 : p k < p' k + 1 := lt_of_mul_lt_mul_right (by linarith [h1.1, h2.2]) hn0.le
  have h4 : p' k < p k + 1 := lt_of_mul_lt_mul_right (by linarith [h2.1, h1.2]) hn0.le
  omega

theorem sum_refine {M : Type*} [AddCommMonoid M] (f : Cell → M) :
    ∑ x ∈ refine_cells g₁ g P, f x = ∑ p ∈ P, ∑ x ∈ parts g₁ g p, f x :=
  sum_biUnion fun _ _ _ _ h => parts_disjoint h

/-- The volume of the fine cells. -/
theorem card_refine (h : g₁ ≤ g) : ((refine_cells g₁ g P).card : ℝ) * side g ^ 3 = P.card * side g₁ ^ 3 := by
  rw [refine_cells, card_biUnion fun _ _ _ _ h => parts_disjoint h, Nat.cast_sum, sum_mul,
    ← side_split h]
  refine (sum_congr rfl fun p _ => ?_).trans (by rw [sum_const, nsmul_eq_mul])
  rw [card_parts]
  ring

/-- The windows of the fine cells on one coarse cell. -/
theorem parts_le (h : g₁ ≤ g) (f : Space → ℝ≥0∞) (hf : Measurable f) (p : Cell) :
    ∑ x ∈ parts g₁ g p, ∫⁻ y, ENNReal.ofReal (bump g x y) * f y ≤ ∫⁻ y in room g₁ p, f y := by
  have hm (x : Cell) : Measurable fun y => ENNReal.ofReal (bump g x y) * f y :=
    (measurable_bump g x).mul hf
  rw [← lintegral_finsetSum _ fun x _ => hm x,
    ← lintegral_indicator (measurableSet_room _ _)]
  refine lintegral_mono fun y => ?_
  dsimp only
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => bump_nonneg _ _ _]
  by_cases hy : y ∈ room g₁ p
  · rw [Set.indicator_of_mem hy]
    refine mul_le_of_le_one_left' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sum_bump_le _ _)
  · rw [sum_eq_zero fun x hx => ?_, ENNReal.ofReal_zero, zero_mul]
    · exact zero_le
    · by_contra hn
      exact hy (parts_room h hx (bump_room hn))

theorem parts_ge (h : g₁ ≤ g) (f : Space → ℝ≥0∞) (hf : Measurable f) {M : ℝ≥0∞} (hM : ∀ y, f y ≤ M)
    (p : Cell) : ∫⁻ y in room g₁ p, f y ≤ (∑ x ∈ parts g₁ g p, ∫⁻ y, ENNReal.ofReal (bump g x y) * f y) +
      M * ENNReal.ofReal (side g₁ ^ 3 * (12 / 2 ^ (g + 3))) := by
  have hw (x : Cell) : MeasurableSet (wall g x) := MeasurableSet.iUnion fun k =>
    (Mass.measurableSet_slab _ _).union (Mass.measurableSet_slab _ _)
  have h1 (y : Space) : (room g₁ p).indicator f y ≤ (∑ x ∈ parts g₁ g p, ENNReal.ofReal (bump g x y) * f y) +
      ∑ x ∈ parts g₁ g p, (wall g x).indicator (fun _ => M) y := by
    by_cases hy : y ∈ room g₁ p
    · rw [Set.indicator_of_mem hy]
      obtain ⟨x, hx, hr⟩ := exists_part h hy
      by_cases hyw : y ∈ wall g x
      · refine le_add_left (le_trans ?_ (single_le_sum (fun _ _ => zero_le) hx))
        rw [Set.indicator_of_mem hyw]; exact hM y
      · refine le_add_right (le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) hx))
        rw [bump_one hr hyw, ENNReal.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  have hm1 : Measurable fun y => ∑ x ∈ parts g₁ g p, ENNReal.ofReal (bump g x y) * f y :=
    Finset.measurable_fun_sum _ fun x _ => (measurable_bump g x).mul hf
  have hm (x : Cell) : Measurable fun y => ENNReal.ofReal (bump g x y) * f y :=
    (measurable_bump g x).mul hf
  rw [← lintegral_indicator (measurableSet_room _ _)]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left hm1, lintegral_finsetSum _ fun x _ => hm x,
    lintegral_finsetSum _ fun x _ => measurable_const.indicator (hw x)]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum fun x _ => (by
    rw [lintegral_indicator (hw x), setLIntegral_const]
    exact mul_le_mul_right (volume_wall g x) M : _ ≤ M * ENNReal.ofReal
      (6 * (side g ^ 3 * (2 / 2 ^ (g + 3)))))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _), card_parts, ← side_split h]
  congr 2
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
