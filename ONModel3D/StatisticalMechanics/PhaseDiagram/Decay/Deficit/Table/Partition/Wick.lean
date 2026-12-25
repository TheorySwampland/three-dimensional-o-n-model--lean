module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Cumulant

/-! Products with removed cumulants. A product `exp (z · f - κ z)` is again an
exponential, so a change of the removed coefficients and the product of several
such factors follow from the functional equation, slow/stratum.md, the second
display: `A(z) A(w) = A(z+w) exp (V(z+w) - V z - V w)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (corrected cumulant removal)

variable {Ω J L : Type} [DecidableEq J] [DecidableEq L]

/-- The products of a family of numbers. -/
def power (t : J → ℝ) : Series J ℝ := fun B => ∏ i ∈ B, t i

/-- The coefficients of a linear form. -/
def single (t : J → ℝ) : Series J ℝ := fun B => if #B = 1 then ∏ i ∈ B, t i else 0

theorem power_eq (t : J → ℝ) : power t = expo (single t) := by
  refine eq_expo prod_empty fun a B h => ?_
  rw [Series.mul_apply, sum_eq_single_of_mem ∅ (empty_mem_powerset B)]
  · simp [slot, single, power, h]
  · intro S hS hn
    have ha : a ∉ S := fun k => h (mem_powerset.1 hS k)
    have : single t (insert a S) = 0 := ite_eq_right (by
      rw [card_insert_of_notMem ha]; simpa using hn)
    rw [slot_apply _ ha, this, zero_mul]

/-- The products of `t` with the coefficients `κ` removed. -/
def wick (κ : Series J ℝ) (t : J → ℝ) : Series J ℝ := power t * expo (-κ)

theorem wick_eq (κ : Series J ℝ) (t : J → ℝ) : wick κ t = expo (single t - κ) := by
  rw [wick, power_eq, ← expo_add, sub_eq_add_neg]

theorem corrected_eq [Fintype J] (κ : Finset J → ℝ) (f : J → Ω → ℝ) (ω : Ω) :
    corrected κ f ω = wick κ (fun i => f i ω) univ := by
  refine .trans ?_ (Series.mul_apply (power fun i => f i ω) (expo (-κ)) univ).symm
  rw [powerset_univ]
  exact sum_congr rfl fun S _ => by rw [← compl_eq_univ_sdiff]; rfl

/-- The change of the removed coefficients. -/
theorem wick_change (κ l : Series J ℝ) (t : J → ℝ) :
    wick κ t = wick l t * expo (l - κ) := by
  rw [wick_eq, wick_eq, ← expo_add]; congr 1; abel

/-- The set is contained in one group. -/
def Within (g : J → L) (A : Finset J) : Prop := ∀ i ∈ A, ∀ j ∈ A, g i = g j

instance (g : J → L) : DecidablePred (Within g) := fun A => by unfold Within; infer_instance

/-- The coefficients on the sets which meet more than one group. -/
def cross (g : J → L) (κ : Series J ℝ) : Series J ℝ := cut (fun A => ¬ Within g A) κ

/-- The product over the groups. -/
def groups [Fintype L] (g : J → L) (F : Series J ℝ) : Series J ℝ :=
  fun B => ∏ l, F (B.filter fun i => g i = l)

/-- The product of exponentials on disjoint groups. -/
theorem groups_expo [Fintype L] (g : J → L) (κ : Series J ℝ) :
    groups g (expo κ) = expo (cut (Within g) κ) := by
  refine eq_expo (by simp [groups]) fun a B h => ?_
  have e (S : Finset J) (l : L) : ({i ∈ B \ S | g i = l} : Finset J) =
      {i ∈ B | g i = l} \ {i ∈ S | g i = l} := by
    ext i; simp only [mem_filter, mem_sdiff]; tauto
  have na : a ∉ B.filter fun i => g i = g a := fun k => h (mem_filter.1 k).1
  have ei : ({i ∈ insert a B | g i = g a} : Finset J) = insert a {i ∈ B | g i = g a} := by
    rw [filter_insert, ite_eq_left rfl]
  rw [groups, ← mul_prod_erase univ _ (mem_univ (g a)), ei, expo_insert κ na, Series.mul_apply,
    sum_mul, Series.mul_apply]
  refine sum_subset_zero_on_sdiff (powerset_mono.2 (filter_subset _ _)) ?_ ?_
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hS
    have hS := mem_powerset.1 h1
    have n : a ∉ S := fun k => h (hS k)
    have : cut (Within g) κ (insert a S) = 0 := ite_eq_right fun w => h2 (mem_powerset.2 fun i hi =>
      mem_filter.2 ⟨hS hi, w i (mem_insert_of_mem hi) a (mem_insert_self a S)⟩)
    rw [slot_apply _ n, this, zero_mul]
  · intro S hS
    have hS := mem_powerset.1 hS
    have hB := hS.trans (filter_subset _ _)
    have n : a ∉ S := fun k => h (hB k)
    have w : Within g (insert a S) := by
      have (i : J) (hi : i ∈ insert a S) : g i = g a := by
        rcases mem_insert.1 hi with rfl | hi
        · rfl
        · exact (mem_filter.1 (hS hi)).2
      exact fun i hi j hj => (this i hi).trans (this j hj).symm
    have c : cut (Within g) κ (insert a S) = κ (insert a S) := ite_eq_left w
    rw [slot_apply _ n, slot_apply _ n, c, groups, mul_assoc,
      ← mul_prod_erase univ (fun l => expo κ {i ∈ B \ S | g i = l}) (mem_univ (g a))]
    congr 2
    · rw [e]; congr 2
      exact (filter_true_of_mem fun i hi => (mem_filter.1 (hS hi)).2).symm
    · refine prod_congr rfl fun l hl => ?_
      have hl := ne_of_mem_erase hl
      rw [e, filter_insert, ite_eq_right (Ne.symm hl), filter_false_of_mem (s := S) fun i hi k =>
        hl (k.symm.trans (mem_filter.1 (hS hi)).2), sdiff_empty]

omit [DecidableEq J] in
theorem cut_single (g : J → L) (t : J → ℝ) : cut (Within g) (single t) = single t := by
  ext A
  rw [cut]; split_ifs with h
  · rfl
  · refine (ite_eq_right fun k => h ?_).symm
    obtain ⟨i, rfl⟩ := card_eq_one.1 k
    intro a ha b hb
    rw [mem_singleton.1 ha, mem_singleton.1 hb]

/-- The product of corrected products on disjoint groups. The blocks of the correction meet
more than one group. -/
theorem prod_wick [Fintype L] (g : J → L) (κ : Series J ℝ) (t : J → ℝ) (B : Finset J) :
    groups g (wick κ t) B = (wick κ t * expo (cross g κ)) B := by
  rw [wick_eq, ← expo_add]
  refine (congrFun (groups_expo g (single t - κ)) B).trans ?_
  refine congrArg (fun F : Series J ℝ => expo F B) ?_
  ext A
  have := congrArg (fun F : Series J ℝ => F A) (cut_single g t)
  simp only [cut, cross, Series.sub_apply, Series.add_apply] at this ⊢
  by_cases h : Within g A <;> simp_all

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
