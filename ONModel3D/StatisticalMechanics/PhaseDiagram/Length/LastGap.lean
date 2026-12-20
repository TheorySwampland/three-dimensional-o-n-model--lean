module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max

/-! The sign between the last two roots of a real polynomial normalized
at one, when all its roots are simple and belong to `(-1, 1)`. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Polynomial Set

theorem exists_last_gap {P : Polynomial ℝ} (h1 : P.eval 1 = 1)
    (hr : P.roots.toFinset.card = P.natDegree)
    (hi : ∀ x ∈ P.roots, x ∈ Ioo (-1) 1) {c : ℝ}
    (hz : ∃ x ∈ P.roots, ∃ y ∈ P.roots, c < x ∧ x < y) :
    ∃ z w : ℝ, c < z ∧ z < w ∧ w < 1 ∧ P.eval z = 0 ∧ P.eval w = 0 ∧
      ∀ t ∈ Ioo z w, P.eval t < 0 := by
  have hcard : P.roots.card = P.natDegree :=
    (card_roots' P).antisymm (hr ▸ P.roots.toFinset_card_le)
  have hn := Multiset.toFinset_card_eq_card_iff_nodup.mp (hr.trans hcard.symm)
  have hs : P.Splits := splits_iff_card_roots.mpr hcard
  let S := P.roots.toFinset
  have he (t : ℝ) : P.eval t = P.leadingCoeff * ∏ r ∈ S, (t - r) := by
    rw [hs.eval_eq_prod_roots]
    simp only [S, Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  have hlt (r : ℝ) (hr : r ∈ S) : r < 1 := (hi r (Multiset.mem_toFinset.mp hr)).2
  have hpos : 0 < P.leadingCoeff := by
    rw [he] at h1
    exact pos_of_mul_pos_left (zero_lt_one.trans_eq h1.symm)
      (Finset.prod_pos fun r hr => sub_pos.mpr (hlt r hr)).le
  obtain ⟨x, hx, y, hy, hcx, hxy⟩ := hz
  have hyS : y ∈ S := Multiset.mem_toFinset.mpr hy
  let w := S.max' ⟨y, hyS⟩
  have hw : w ∈ S := S.max'_mem _
  have hxw : x < w := hxy.trans_le (S.le_max' y hyS)
  have hxS : x ∈ S.erase w := Finset.mem_erase.mpr ⟨hxw.ne, Multiset.mem_toFinset.mpr hx⟩
  let z := (S.erase w).max' ⟨x, hxS⟩
  have hzS : z ∈ S.erase w := (S.erase w).max'_mem _
  obtain ⟨hzw, hz⟩ := Finset.mem_erase.mp hzS
  refine ⟨z, w, hcx.trans_le ((S.erase w).le_max' x hxS),
    lt_of_le_of_ne (S.le_max' z hz) hzw, hlt w hw,
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz),
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp hw), ?_⟩
  intro t ht
  rw [he, ← Finset.mul_prod_erase S (fun r => t - r) hw]
  exact mul_neg_of_pos_of_neg hpos (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2)
    (Finset.prod_pos fun r hr => sub_pos.mpr (((S.erase w).le_max' r hr).trans_lt ht.1)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
