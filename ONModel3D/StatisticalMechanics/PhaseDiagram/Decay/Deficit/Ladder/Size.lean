module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Block
public import Mathlib.Analysis.Normed.Ring.Basic

/-! The sum norm on functions of finite sets and the expansion of the exponential and
the logarithm to the second order. The algebra behind positive/change.md (3) and
positive/companion.md (3) for one report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J]

section Basic

omit [DecidableEq J]

/-- The sum of the absolute values. -/
def ell (F : Series J ℝ) : ℝ := ∑ B, |F B|

theorem ell_nonneg (F : Series J ℝ) : 0 ≤ ell F := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_ell (F : Series J ℝ) (B : Finset J) : |F B| ≤ ell F :=
  single_le_sum (f := fun B => |F B|) (fun _ _ => abs_nonneg _) (mem_univ B)

theorem ell_add_le (F G : Series J ℝ) : ell (F + G) ≤ ell F + ell G := by
  simp only [ell, ← sum_add_distrib]
  exact sum_le_sum fun B _ => abs_add_le _ _

theorem ell_neg (F : Series J ℝ) : ell (-F) = ell F := by
  simp only [ell, Series.neg_apply, abs_neg]

theorem ell_zero : ell (0 : Series J ℝ) = 0 := by simp [ell]

theorem eq_zero_of_ell {F : Series J ℝ} (h : ell F = 0) : F = 0 := by
  ext B
  exact abs_eq_zero.mp ((abs_le_ell F B).trans_eq h |>.antisymm (abs_nonneg _))

end Basic

theorem ell_mul_le (F G : Series J ℝ) : ell (F * G) ≤ ell F * ell G := by
  calc ell (F * G) ≤ ∑ B : Finset J, ∑ S ∈ B.powerset, |F S| * |G (B \ S)| :=
        sum_le_sum fun B _ => by
          rw [Series.mul_apply]
          exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun S _ => abs_mul _ _)
    _ = ∑ z ∈ univ.sigma fun B : Finset J => B.powerset, |F z.2| * |G (z.1 \ z.2)| :=
        sum_sigma' _ _ _
    _ = ∑ z ∈ (univ.sigma fun B : Finset J => B.powerset).image fun z => (z.2, z.1 \ z.2),
          |F z.1| * |G z.2| := by
        rw [sum_image]
        rintro ⟨B,S⟩ h ⟨B',S'⟩ h' he
        simp only [mem_coe, mem_sigma, mem_univ, true_and, mem_powerset, Prod.mk.injEq] at h h' he
        obtain ⟨rfl,he⟩ := he
        rw [← union_sdiff_of_subset h, he, union_sdiff_of_subset h']
    _ ≤ ∑ z : Finset J × Finset J, |F z.1| * |G z.2| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ell F * ell G := by rw [ell, ell, sum_mul_sum, ← univ_product_univ, sum_product]

/-- The series with a constant only. -/
def constant (J : Type) [DecidableEq J] (c : ℝ) : Series J ℝ := fun B => if B = ∅ then c else 0

omit [Fintype J] in
theorem constant_mul (c : ℝ) (F : Series J ℝ) (B : Finset J) : (constant J c * F) B = c * F B := by
  rw [Series.mul_apply, sum_eq_single_of_mem ∅ (empty_mem_powerset B)
    fun S _ hS => by simp [constant, hS]]
  simp [constant]

/-- The constants. -/
def const : ℝ →+* Series J ℝ where
  toFun := constant J
  map_one' := rfl
  map_zero' := by ext B; exact ite_self _
  map_add' a b := by ext B; rw [Series.add_apply]; simp only [constant]; split_ifs <;> simp
  map_mul' a b := by
    ext B
    rw [constant_mul]
    simp only [constant]
    split_ifs <;> simp

omit [Fintype J] in
theorem const_apply (c : ℝ) (B : Finset J) : (const c : Series J ℝ) B = if B = ∅ then c else 0 := rfl

omit [Fintype J] in
theorem const_mul_apply (c : ℝ) (F : Series J ℝ) (B : Finset J) : (const c * F : Series J ℝ) B = c * F B :=
  constant_mul c F B

theorem ell_const (c : ℝ) : ell (const c : Series J ℝ) = |c| := by
  rw [ell, sum_eq_single_of_mem ∅ (mem_univ _) fun S _ hS => by simp [const_apply, hS]]
  simp [const_apply]

theorem ell_const_mul (c : ℝ) (F : Series J ℝ) : ell (const c * F) = |c| * ell F := by
  rw [ell, ell, mul_sum]
  exact sum_congr rfl fun B _ => by rw [const_mul_apply, abs_mul]

omit [DecidableEq J] in
theorem ell_cut_le (p : Finset J → Prop) [DecidablePred p] (F : Series J ℝ) :
    ell (cut p F) ≤ ell F := sum_le_sum fun B _ => by
  rw [cut]; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- The normed ring of functions of finite sets. -/
@[instance_reducible]
def seriesRing : NormedCommRing (Series J ℝ) where
  norm := ell
  dist F G := ell (F - G)
  dist_self F := by rw [sub_self, ell_zero]
  dist_comm F G := by rw [← neg_sub, ell_neg]
  dist_triangle F G H := by
    rw [← sub_add_sub_cancel F G H]; exact ell_add_le _ _
  eq_of_dist_eq_zero h := sub_eq_zero.mp (eq_zero_of_ell h)
  dist_eq F G := by
    change ell (F - G) = ell (-F + G)
    rw [← ell_neg, neg_sub, neg_add_eq_sub]
  norm_mul_le := ell_mul_le

/-- The sum over the partitions with a coefficient depending on the number of the parts. -/
def parted (c : ℕ → ℝ) (m : Series J ℝ) : Series J ℝ := fun B =>
  ∑ π : Finpartition B, c #π.parts * ∏ A ∈ π.parts, m A

omit [Fintype J] in
theorem parted_one {m : Series J ℝ} (h0 : m ∅ = 0) :
    parted (fun k => if k = 1 then 1 else 0) m = m := by
  ext B
  rcases eq_or_ne B ∅ with rfl | hB
  · rw [parted, Fintype.sum_unique, parts_empty, h0]; simp
  · rw [parted, sum_eq_single_of_mem (Finpartition.indiscrete hB) (mem_univ _) fun π _ hπ => ?_]
    · rw [Finpartition.indiscrete_parts, card_singleton, ite_eq_left rfl, one_mul]
      exact prod_singleton m B
    · refine mul_eq_zero_of_left (ite_eq_right fun h => hπ ?_) _
      obtain ⟨A,hA⟩ := card_eq_one.mp h
      have h1 := π.sup_parts
      rw [hA, sup_singleton, id] at h1
      refine Finpartition.ext ?_
      rw [hA, h1, Finpartition.indiscrete_parts]

omit [Fintype J] in
theorem parted_two {m : Series J ℝ} (h0 : m ∅ = 0) (B : Finset J) :
    2 * parted (fun k => if k = 2 then 1 else 0) m B = (m * m) B := by
  have h := sum_mark B fun A P => m A * ((if #P = 1 then 1 else 0) * ∏ C ∈ P, m C)
  have h1 (π : Finpartition B) : ∑ A ∈ π.parts, m A * ((if #(π.parts.erase A) = 1 then 1 else 0) *
      ∏ C ∈ π.parts.erase A, m C) = 2 * ((if #π.parts = 2 then 1 else 0) * ∏ C ∈ π.parts, m C) := by
    have h2 : ∀ A ∈ π.parts, m A * ((if #(π.parts.erase A) = 1 then 1 else 0) *
        ∏ C ∈ π.parts.erase A, m C) = (if #π.parts = 2 then 1 else 0) * ∏ C ∈ π.parts, m C := by
      intro A hA
      rw [mul_left_comm, mul_part m hA, card_erase_of_mem hA]
      have h3 : #π.parts - 1 = 1 ↔ #π.parts = 2 := by omega
      simp only [h3]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
    split_ifs with h3
    · rw [h3]; norm_num
    · simp
  simp only [h1, ← mul_sum] at h
  have h3 (A : Finset J) : ∑ π : Finpartition (B \ A), (if #π.parts = 1 then 1 else 0) *
      ∏ C ∈ π.parts, m C = m (B \ A) := congrFun (parted_one h0) (B \ A)
  simp only [h3] at h
  refine h.trans ?_
  rw [Series.mul_apply]
  refine sum_subset (erase_subset _ _) fun A hA hA' => ?_
  have h4 : A = ∅ := by
    by_contra hne
    exact hA' (mem_erase.mpr ⟨hne, hA⟩)
  rw [h4, h0, zero_mul]

omit [Fintype J] in
theorem parted_zero (m : Series J ℝ) :
    parted (fun k => if k = 0 then 1 else 0) m = (1 : Series J ℝ) := by
  ext B
  rw [Series.one_apply]
  split_ifs with h
  · subst h
    rw [parted, Fintype.sum_unique, parts_empty, card_empty, ite_eq_left rfl, one_mul]
    exact prod_empty
  · refine sum_eq_zero fun π _ => mul_eq_zero_of_left (ite_eq_right fun h1 => h ?_) _
    rw [card_eq_zero] at h1
    exact Finpartition.parts_eq_empty_iff.mp h1

/-- The number of the partitions of the subsets with weights. -/
def partedBound (c : ℕ → ℝ) (J : Type) [Fintype J] [DecidableEq J] : ℝ :=
  ∑ B : Finset J, ∑ π : Finpartition B, |c #π.parts|

theorem partedBound_nonneg (c : ℕ → ℝ) : 0 ≤ partedBound c J :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype J] in
/-- The remainder after the second order is the sum over the partitions with at least three parts. -/
theorem parted_rest (c : ℕ → ℝ) {m : Series J ℝ} (h0 : m ∅ = 0) (B : Finset J) : (parted c m -
    (const (c 0) + const (c 1) * m + const (c 2 / 2) * (m * m)) : Series J ℝ) B =
      ∑ π : Finpartition B, (if 3 ≤ #π.parts then c #π.parts else 0) * ∏ A ∈ π.parts, m A := by
  have h3 := congrFun (parted_zero m) B
  have h4 := congrFun (parted_one h0) B
  have h5 := parted_two h0 B
  rw [Series.sub_apply, Series.add_apply, Series.add_apply, const_mul_apply, const_mul_apply,
    ← mul_one (const (c 0)), const_mul_apply, ← h3, ← h5]
  rw [← h4]
  rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
  simp only [parted, mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun π _ => ?_
  generalize #π.parts = k
  generalize ∏ A ∈ π.parts, m A = P
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk
  · simp
  · simp
  · simp
  · have a0 : k ≠ 0 := by omega
    have a1 : k ≠ 1 := by omega
    have a2 : k ≠ 2 := by omega
    simp [hk, a0, a1, a2]

/-- The expansion to the second order. -/
theorem parted_expand (c : ℕ → ℝ) {m : Series J ℝ} (h0 : m ∅ = 0) {M : ℝ} (hM : 1 ≤ M)
    (h1 : ell m ≤ M) :
    ell (parted c m - (const (c 0) + const (c 1) * m + const (c 2 / 2) * (m * m))) ≤
      partedBound c J * (M ^ Fintype.card J * ell m ^ 3) := by
  have h2 := parted_rest c h0
  rw [ell, partedBound, sum_mul]
  refine sum_le_sum fun B _ => ?_
  rw [h2, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [abs_mul]
  split_ifs with hk
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_prod π.parts m).trans_le ?_
    calc ∏ A ∈ π.parts, |m A| ≤ ∏ _A ∈ π.parts, ell m :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A _ => abs_le_ell m A
      _ = ell m ^ #π.parts := prod_const _
      _ = ell m ^ (#π.parts - 3) * ell m ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ ≤ M ^ Fintype.card J * ell m ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (ell_nonneg m) 3)
          refine (pow_le_pow_left₀ (ell_nonneg m) h1 _).trans (pow_le_pow_right₀ hM ?_)
          exact (Nat.sub_le _ _).trans (π.card_parts_le_card.trans (card_le_univ B))
  · rw [abs_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _)
      (pow_nonneg (ell_nonneg m) 3))

omit [Fintype J] in
theorem expo_eq_parted (m : Series J ℝ) : expo m = parted (fun _ => 1) m := by
  ext B; simp only [expo, parted, one_mul]

omit [Fintype J] in
theorem loga_eq_parted (m : Series J ℝ) :
    loga m = parted (fun k => (-1) ^ (k-1) * ((k-1).factorial : ℝ)) m := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
