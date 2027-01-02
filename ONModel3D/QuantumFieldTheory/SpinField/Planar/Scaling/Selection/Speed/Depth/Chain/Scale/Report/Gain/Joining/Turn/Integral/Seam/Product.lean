module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pair

/-! The same signed finite measure can be used in both factors, including repeated template labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset
open scoped Classical

variable {ι α : Type} [Fintype ι]

theorem product (D c : ι → ℝ) (x y : ι → α)
    (h : ∀ f : α → ℝ, (∑ i, D i * (c i * f (x i))) = ∑ i, D i * f (y i))
    (V : α × α → ℝ) :
    (∑ i : ι × ι, D i.1 * D i.2 * (c i.1 * c i.2 * V (x i.1,x i.2))) =
      ∑ i : ι × ι, D i.1 * D i.2 * V (y i.1,y i.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  calc
    _ = ∑ i, D i * (c i * ∑ j, D j * (c j * V (x i,x j))) := by
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ac_rfl
    _ = ∑ i, D i * (c i * ∑ j, D j * V (x i,y j)) :=
      sum_congr rfl fun i _ => congrArg (fun u => D i * (c i * u)) (h fun z => V (x i,z))
    _ = ∑ i, D i * ∑ j, D j * V (y i,y j) := h fun z => ∑ j, D j * V (z,y j)
    _ = _ := by simp only [mul_sum,mul_assoc]

def exchange (α : Type) : Equiv.Perm ((α × α) × (α × α)) where
  toFun i := ((i.2.1,i.1.2),(i.1.1,i.2.2))
  invFun i := ((i.2.1,i.1.2),(i.1.1,i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
