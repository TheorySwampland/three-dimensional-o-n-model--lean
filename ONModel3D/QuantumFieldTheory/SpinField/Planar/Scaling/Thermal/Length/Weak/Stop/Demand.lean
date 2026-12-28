module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Node

/-! Put the costs of the individual first-entrance problems onto
one common tree. Each eligible approach is paid at exactly the step
where its window enters the selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal Classical

namespace Stop

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    (G : Bridge.Graph I E) (q : I → ℝ) (a b : I)
    {U : α → I → (I → ℝ) → ℝ≥0∞}

private def item (U : α → I → (I → ℝ) → ℝ≥0∞) (z : α) (u : List I) (y : I) :=
  if z ∈ born Z f A Q u y then
    ENNReal.ofReal (f z) * arrival G q a y u (fun t => U z y (t 0))
  else 0

private theorem item_sum (hm : ∀ z y, Measurable (U z y)) (u : List I) (y : I) :
    arrival G q a y u (fun t => due Z f A Q U u y (t 0)) =
      ∑ z ∈ Z, item Z f A Q G q a U z u y := by
  let H (z : α) (t : History I) := U z y (t 0)
  have hh (z) : Measurable (H z) := (hm z y).comp (measurable_pi_apply 0)
  unfold item
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
    (born_sub Z f A Q u y)]
  unfold due
  rw [arrival_sum G _ _ _ _ _
    (F := fun z t => ENNReal.ofReal (f z) * H z t) (fun z => (hh z).const_mul _)]
  exact Finset.sum_congr rfl fun z _ => arrival_const_mul G _ _ _ _ _ (hh z)

private theorem covers {z : α} (hz : z ∈ Z) (U : α → I → (I → ℝ) → ℝ≥0∞) :
    ENNReal.ofReal (f z) * Choose.bill Z f A Q G q a b z (U z) ≤
      ∑' u, ∑ y, item Z f A Q G q a U z u y := by
  have h := tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun p : Cut (A z) (· ≠ b) => p.val) from Subtype.val_injective)
    (fun v => item Z f A Q G q a U z v.1 v.2)
  rw [tsum_prod'] at h
  simp only [tsum_fintype] at h
  refine le_trans ?_ h
  rw [Choose.bill,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  by_cases hp : Choose.total Z f A p.val.1 < Q
  · simp only [Choose.select,ite_eq_left hp,one_mul,item,ite_eq_left (born_at Z f A Q hz p hp),
      le_refl]
  · rw [Choose.select,ite_eq_right hp,zero_mul,mul_zero]
    exact zero_le

theorem draw_le_tree (hm : ∀ z y, Measurable (U z y)) :
    Choose.draw Z f A Q G q a b U ≤ ∑' u, node G a q (due Z f A Q U) u := by
  have h (u : List I) :
      node G a q (due Z f A Q U) u = ∑ z ∈ Z, ∑ y, item Z f A Q G q a U z u y := by
    rw [node, Finset.sum_comm (s := Z)]
    exact Finset.sum_congr rfl fun y _ => item_sum Z f A Q G q a hm u y
  simp_rw [h]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_le_sum fun _ hz => covers Z f A Q G q a b hz U

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
