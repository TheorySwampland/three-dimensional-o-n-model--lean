module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Definition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity

/-! Each finite orbit segment of a free ultrafilter reads exactly
the number of visits to the set in a block of ordinary indices.
The starting indices realizing the entire segment belong to the
same ultrafilter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open Filter
open Scaling.FirstZero.Return (Tail shift shift_up)

private theorem visits (E : Set ℕ) (x : Tail) (n : ℕ) :
    ∀ᶠ i in (x.val : Filter ℕ),
      birkhoffSum shift (flag E) n x = (History.count E i (i+n) : ℝ) := by
  classical
  have read (j : ℕ) : ∀ᶠ i in (x.val : Filter ℕ),
      flag E (shift^[j] x) = if i+j ∈ E then 1 else 0 := by
    have hh : shift^[j] x ∈ sectionOf E ↔ ∀ᶠ i in (x.val : Filter ℕ), i+j ∈ E := by
      change E ∈ (shift^[j] x).val ↔ _
      rw [shift_up]
      rfl
    by_cases hm : shift^[j] x ∈ sectionOf E
    · filter_upwards [hh.mp hm] with i hi
      rw [flag_apply, Set.indicator_of_mem hm, ite_eq_left hi]
      rfl
    filter_upwards [Ultrafilter.eventually_not.mpr (hh.not.mp hm)] with i hi
    rw [flag_apply, Set.indicator_of_notMem hm, ite_eq_right hi]
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr fun j _ => read j] with i hi
  rw [birkhoffSum, History.count, Finset.natCast_card_filter, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl hi

theorem average {E : Set ℕ} {γ : ℝ} {n : ℕ}
    (h : ∃ᶠ i : ℕ in atTop, γ * (↑(n+1:ℕ):ℝ) ≤ (History.count E i (i+(n+1)):ℝ)) :
    ∃ x : Tail, γ ≤ birkhoffAverage ℝ shift (flag E) (n+1) x := by
  obtain ⟨U,hU⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp h)
  let x : Tail := ⟨U,hU.trans inf_le_left⟩
  have hx : ∀ᶠ i in (x.val : Filter ℕ),
      γ * (↑(n+1:ℕ):ℝ) ≤ (History.count E i (i+(n+1)):ℝ) :=
    le_principal_iff.mp (hU.trans inf_le_right)
  obtain ⟨i,hi,he⟩ := (hx.and (visits E x (n+1))).exists
  refine ⟨x,?_⟩
  rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by positivity), he]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
