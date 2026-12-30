module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Double
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two tables form one layered table. The precision of a site is the
weight of its height cell times the fixed factor of its fine cell, plus
the fixed weight of its cell in the first table. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter.Window (Near)
open Recovery.Letter.Height (panel targets mem_targets)
open Block (width)
open scoped ENNReal Topology Classical

variable {I₀ I₁ I₂ : Type} [Fintype I₀] [Fintype I₁] [Fintype I₂]
    {n : ℕ} {d K m : ℝ} {c v : Site} {L : ℕ} {C : Near × I₀ → Finset Site}
    {tag : Near × I₀ → Bool} {D₁ : I₁ → Finset Site} {t : I₁ → Bool} {D₂ : I₂ → Finset Site}
    {h : I₂ → Near × I₀} {a : I₁ → ℝ} {κ : I₂ → ℝ}

/-- The side of a row of the joined table. -/
@[expose] def side (tag : Near × I₀ → Bool) (t : I₁ → Bool) (h : I₂ → Near × I₀) : I₁ ⊕ I₂ → Bool :=
  Sum.elim t (tag ∘ h)

variable (H : Double n d K m c L v C tag D₁ t D₂ h a κ)

include H

omit [Fintype I₁] [Fintype I₂] in
private theorem in_height {x : Site} (hx : x ∈ Block.ball c L v 3) : ∃ k, x ∈ C k := by
  rw [← H.heights.cover] at hx
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
  exact ⟨k,hk⟩

omit [Fintype I₁] [Fintype I₂] in
private theorem side_eq {x : Site} {k : Near × I₀} (hk : x ∈ C k) {i : I₁ ⊕ I₂}
    (hx : x ∈ Sum.elim D₁ D₂ i) : side tag t h i = tag k := by
  rcases i with i | j
  · exact (H.tags i x hx k hk).symm
  · have he : h j = k := by_contra fun hn => disjoint_left.mp (H.heights.cells hn) (H.inside j hx) hk
    exact congrArg tag he

omit [Fintype I₁] [Fintype I₂] in
private theorem panel_weight {x : Site} {k : Near × I₀} (hk : x ∈ C k)
    (e : Near → I₀ → unitInterval) (b : Bool) :
    (panel C tag m e b).weight x = m * (1 + (e k.1 k.2 : ℝ)) := by
  change (∑ i, if x ∈ C i then m * (1 + (e i.1 i.2 : ℝ)) else 0) = _
  rw [sum_eq_single k,ite_eq_left hk]
  · intro i _ hi
    exact ite_eq_right fun hx => disjoint_left.mp (H.heights.cells hi) hx hk
  · exact fun hn => (hn (mem_univ k)).elim

private theorem row_sum {x : Site} {k : Near × I₀} (hk : x ∈ C k) {X : ℝ} (hX : 0 < X)
    (hm : 0 < m) (e : Near → I₀ → unitInterval) :
    (∑ i with x ∈ Sum.elim D₁ D₂ i, doubleAmp X m h a κ e i ^ 2) =
      (secondFactor D₂ κ x * (m * (1 + (e k.1 k.2 : ℝ))) + firstWeight D₁ a x) / X := by
  rw [sum_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,doubleAmp]
  have h₁ : (∑ i, if x ∈ D₁ i then Real.sqrt (a i / X) ^ 2 else 0) = firstWeight D₁ a x / X := by
    unfold firstWeight
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · exact Real.sq_sqrt (div_pos (H.positive i) hX).le
    · exact (zero_div X).symm
  obtain ⟨j,hj⟩ := H.cover k x hk
  have hh : h j = k := by_contra fun hn => disjoint_left.mp (H.heights.cells hn) (H.inside j hj) hk
  have h₂ : (∑ j, if x ∈ D₂ j then
      Real.sqrt (κ j * (m * (1 + (e (h j).1 (h j).2 : ℝ))) / X) ^ 2 else 0) =
        secondFactor D₂ κ x * (m * (1 + (e k.1 k.2 : ℝ))) / X := by
    rw [sum_eq_single j,ite_eq_left hj,H.factor_eq hj,hh]
    · refine Real.sq_sqrt (div_nonneg (mul_nonneg (zero_le_one.trans (H.factor j).1) ?_) hX.le)
      exact mul_nonneg hm.le (add_nonneg zero_le_one (e k.1 k.2).property.1)
    · intro i _ hi
      exact ite_eq_right fun hx => disjoint_left.mp (H.second hi) hx hj
    · exact fun hn => (hn (mem_univ j)).elim
  refine (congrArg₂ (· + ·) (Eq.trans (sum_congr rfl fun i _ => by congr) h₁)
    (Eq.trans (sum_congr rfl fun j _ => by congr) h₂)).trans ?_
  rw [add_div,add_comm]

theorem Double.layered {ν : Mesh.Grid.Law} (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
    (hm : 1 ≤ m) (e : Near → I₀ → unitInterval) :
    Layered ν (2*K*m) d c L v (Sum.elim D₁ D₂) (univ.filter fun i => side tag t h i = false)
      (univ.filter fun i => side tag t h i = true) (doubleAmp (boxSum ν (width L)) m h a κ e)
      (fun b => loaded (secondFactor D₂ κ) (firstWeight D₁ a) (panel C tag m e b)) := by
  have hX := Threshold.boxSum_pos hν (width L)
  have hm₀ := zero_lt_one.trans_le hm
  have hK₀ := zero_lt_one.trans_le hK
  have hball (i : I₁ ⊕ I₂) : Sum.elim D₁ D₂ i ⊆ Block.ball c L v 3 := by
    rcases i with i | j
    · exact H.ball i
    · refine (H.inside j).trans ?_
      rw [← H.heights.cover]
      exact subset_biUnion_of_mem C (mem_univ _)
  have hside {b : Bool} {i : I₁ ⊕ I₂} : i ∈ (if b then univ.filter fun i => side tag t h i = true
      else univ.filter fun i => side tag t h i = false) ↔ side tag t h i = b := by
    cases b <;> simp
  refine ⟨?_,?_,fun x => ?_,hball,fun i => ?_,fun i hi x hx => ?_,fun i hi x hx => ?_,fun i => ?_,
    fun i => ?_,fun b => ?_,fun b x hx => ?_⟩
  · ext i
    simp only [mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact Bool.eq_false_or_eq_true _ |>.symm
  · refine disjoint_filter.mpr fun i _ h₁ h₂ => ?_
    rw [h₁] at h₂
    exact Bool.false_ne_true h₂
  · have h₁ := at_most_one H.first x
    have h₂ := at_most_one H.second x
    rw [card_filter] at h₁ h₂ ⊢
    rw [Fintype.sum_sum_type]
    exact add_le_add h₁ h₂
  · rcases i with i | j
    · exact H.small₁ i
    · exact H.small₂ j
  · obtain ⟨k,hk⟩ := in_height H (hball i hx)
    exact H.inner k ((side_eq H hk hx).symm.trans (mem_filter.mp hi).2) hk
  · obtain ⟨k,hk⟩ := in_height H (hball i hx)
    exact H.outer k ((side_eq H hk hx).symm.trans (mem_filter.mp hi).2) hk
  · rcases i with i | j
    · exact Real.sqrt_pos.mpr (div_pos (H.positive i) hX)
    · refine Real.sqrt_pos.mpr (div_pos (mul_pos (zero_lt_one.trans_le (H.factor j).1)
        (mul_pos hm₀ ?_)) hX)
      exact add_pos_of_pos_of_nonneg one_pos (e (h j).1 (h j).2).property.1
  · rcases i with i | j
    · refine (Real.sq_sqrt (div_pos (H.positive i) hX).le).le.trans
        (div_le_div_of_nonneg_right ((H.bound i).trans ?_) hX.le)
      have := mul_pos hK₀ hm₀
      linarith only [this]
    · have he := (e (h j).1 (h j).2).property
      have hp : 0 ≤ m * (1 + (e (h j).1 (h j).2 : ℝ)) :=
        mul_nonneg hm₀.le (add_nonneg zero_le_one he.1)
      refine (Real.sq_sqrt (div_nonneg (mul_nonneg (zero_le_one.trans (H.factor j).1) hp)
        hX.le)).le.trans (div_le_div_of_nonneg_right ?_ hX.le)
      refine (mul_le_mul (H.factor j).2 (mul_le_mul_of_nonneg_left
        (show 1 + (e (h j).1 (h j).2 : ℝ) ≤ 2 by linarith only [he.2]) hm₀.le) hp hK₀.le).trans_eq ?_
      ring
  · ext x
    change x ∈ targets C tag b ↔ _
    rw [mem_targets,mem_biUnion]
    constructor
    · rintro ⟨k,hb,hk⟩
      obtain ⟨j,hj⟩ := H.cover k x hk
      exact ⟨.inr j,hside.mpr ((side_eq H (i := .inr j) hk hj).trans hb),hj⟩
    · rintro ⟨i,hi,hx⟩
      obtain ⟨k,hk⟩ := in_height H (hball i hx)
      exact ⟨k,(side_eq H hk hx).symm.trans (hside.mp hi),hk⟩
  · obtain ⟨k,hb,hk⟩ := mem_targets.mp (show x ∈ targets C tag b from hx)
    have hs : ((if b then univ.filter fun i => side tag t h i = true
        else univ.filter fun i => side tag t h i = false).filter fun i => x ∈ Sum.elim D₁ D₂ i) =
          univ.filter fun i => x ∈ Sum.elim D₁ D₂ i := by
      ext i
      rw [mem_filter,mem_filter,hside]
      exact ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨(side_eq H hk h.2).trans hb,h.2⟩⟩
    rw [hs,row_sum H hk hX hm₀ e]
    change (secondFactor D₂ κ x * (panel C tag m e b).weight x + firstWeight D₁ a x) / _ = _
    rw [panel_weight H hk e b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
