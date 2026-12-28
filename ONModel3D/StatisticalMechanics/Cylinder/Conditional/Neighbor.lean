module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Tree
import Mathlib.Tactic

/-! Locality of one score on a periodic graph, including repeated neighbors and loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}


open FixedCenter.Large.Spectrum (step)

def near (p : Site →+ T) (i : T) :=
  insert i ((univ.image fun d : Fin 3 => i + step p d) ∪
    (univ.image fun d : Fin 3 => i - step p d))

def edge (β : ℝ) (p : Site →+ T) (i j : T) : ℝ :=
  if i = j then 0 else interaction β p i j

def scale (β : ℝ) := 1 + 6 * β

theorem scale_ge (hb : 0 ≤ β) : 1 ≤ scale β := le_add_of_nonneg_right (by positivity)

theorem scale_nonneg (hb : 0 ≤ β) : 0 ≤ scale β := zero_le_one.trans (scale_ge hb)

omit [Fintype T] in
theorem near_self (p : Site →+ T) (i : T) : i ∈ near p i := mem_insert_self _ _

omit [Fintype T] in
theorem mem_near (p : Site →+ T) (i j : T) :
    j ∈ near p i ↔ j = i ∨ (∃ d : Fin 3, i + step p d = j) ∨ (∃ d : Fin 3, j + step p d = i) := by
  simp only [near, mem_insert, mem_union, mem_image, mem_univ, true_and]
  exact or_congr Iff.rfl (or_congr Iff.rfl (
    exists_congr fun _ => by rw [eq_comm, eq_sub_iff_add_eq]))

omit [Fintype T] in
theorem near_symm (p : Site →+ T) (i j : T) : j ∈ near p i ↔ i ∈ near p j := by
  rw [mem_near, mem_near, eq_comm]
  exact or_congr Iff.rfl or_comm

omit [Fintype T] in
theorem card_near (p : Site →+ T) (i : T) : (near p i).card ≤ 7 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _ |>.trans ?_)
  simp

omit [Fintype T] in
theorem edge_nonneg (hb : 0 ≤ β) (p : Site →+ T) (i j : T) : 0 ≤ edge β p i j := by
  rw [edge]
  split
  · exact le_rfl
  exact Sign.interaction_nonneg hb p i j

omit [Fintype T] in
theorem edge_symm (β : ℝ) (p : Site →+ T) (i j : T) : edge β p i j = edge β p j i := by
  simp only [edge, Sign.interaction_symm β p i j, eq_comm (a := i) (b := j)]

omit [Fintype T] in
theorem edge_zero (β : ℝ) {i j : T} (hj : j ∉ near p i) : edge β p i j = 0 := by
  rw [mem_near] at hj
  push Not at hj
  rw [edge, ite_eq_right (Ne.symm hj.1)]
  exact sum_eq_zero fun d _ => by
    change (if i + step p d = j then β else 0) + (if j + step p d = i then β else 0) = 0
    rw [ite_eq_right (hj.2.1 d), ite_eq_right (hj.2.2 d), add_zero]

theorem interaction_sum (β : ℝ) (p : Site →+ T) (i : T) :
    ∑ j, interaction β p i j = 6 * β := by
  unfold interaction
  rw [sum_comm]
  have h (d : Fin 3) : ∑ j : T, ((if i + step p d = j then β else 0) +
      if j + step p d = i then β else 0) = β + β := by
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
    simp only [← eq_sub_iff_add_eq, sum_ite_eq', mem_univ, ite_true]
  change (∑ d : Fin 3, ∑ j : T, ((if i + step p d = j then β else 0) +
      if j + step p d = i then β else 0)) = _
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem edge_sum (hb : 0 ≤ β) (p : Site →+ T) (i : T) :
    ∑ j, edge β p i j ≤ 6 * β := by
  refine le_trans ?_ (interaction_sum β p i).le
  refine sum_le_sum fun j _ => ?_
  rw [edge]
  split
  · exact Sign.interaction_nonneg hb p i j
  exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
