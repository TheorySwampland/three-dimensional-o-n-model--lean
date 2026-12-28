module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-! Sum the dipole bound over an independent set of negative endpoints per row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad

open NonGaussian.Relative.Weak (State pad)
open NonGaussian.Bridge.Arm (labels)

variable {J : State} {X : List Site} {D : Finset Site} {B : Site → Finset Site} {b : ℝ}

/-- The cells may end at the edge of the ambient block. The opposite
endpoints are sampled with replacement from the full ambient block. -/
theorem collect (hn : X.Nodup) (hb : 0 ≤ b)
    (hs : ∀ x ∈ X, B x ⊆ D)
    (hr : ∀ x ∈ X, b * D.card ≤ ∑ y ∈ B x, J.pair x y / 4)
    (hw : ∀ f : Site → Site, (∀ x ∈ X, f x ∈ B x) →
      (X.map fun x => J.pair x (f x) / 4).prod ≤ J.read (pad f X)) :
    Bound J D X b := by
  classical
  let w (i : Fin X.length) (y : ↥D) :=
    if y.val ∈ B (X.get i) then J.pair (X.get i) y.val / 4 else 0
  have hl (i : Fin X.length) : b * D.card ≤ ∑ y : ↥D, w i y := by
    have hi := X.get_mem i
    unfold w
    rw [Finset.sum_coe_sort D (fun y =>
      if y ∈ B (X.get i) then J.pair (X.get i) y / 4 else 0),← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hs _ hi)]
    exact hr _ hi
  unfold Bound
  rw [← Fin.prod_const]
  refine (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hb (Nat.cast_nonneg D.card))
    (fun i _ => hl i)).trans ?_
  rw [Fintype.prod_sum w]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : ∀ i, (a i).val ∈ B (X.get i)
  · let f := Function.extend X.get (fun i => (a i).val) id
    have hf (i : Fin X.length) : f (X.get i) = (a i).val := hn.injective_get.extend_apply _ _ _
    have hmem (x : Site) (hx : x ∈ X) : f x ∈ B x := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      rw [hf]
      exact ha i
    have he : X.map f = List.ofFn (fun i => (a i).val) := by
      rw [← List.ofFn_getElem_eq_map]
      exact congrArg List.ofFn (funext hf)
    have hh := hw f hmem
    rw [pad,he,← List.ofFn_getElem_eq_map,List.prod_ofFn] at hh
    refine le_trans (Finset.prod_congr rfl (fun i _ => ?_)).le hh
    change w i (a i) = J.pair (X.get i) (f (X.get i)) / 4
    rw [hf]
    exact ite_eq_left (ha i)
  · obtain ⟨i,hi⟩ := not_forall.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show w i (a i) = 0 from ite_eq_right hi)]
    exact J.nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad
