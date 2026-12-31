module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Product

/-! Factorization of all one-site tests gives the exact array law. The
same criterion survives grouping arbitrary complete daughter families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open scoped Classical

variable {I D B W : Type} [Fintype I] [Fintype D] [Fintype B] [Fintype W]
    {p : Law W} {x : W → I → B} {K : I → Law B}

def Independent (p : Law W) (x : W → I → B) (K : I → Law B) :=
  ∀ g : I → B → ℝ, p.mean (fun w => ∏ i, g i (x w i)) = ∏ i, (K i).mean (g i)

theorem Independent.image [DecidableEq I] (h : Independent p x K) :
    Image p (Law.array K) x := by
  intro y
  have hm := h (fun i b => if b = y i then 1 else 0)
  simp only [Law.mean,Fintype.prod_boole,← funext_iff,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at hm
  rw [Meet.Prefix.collect,sum_filter]
  refine Eq.trans (sum_congr rfl (fun w _ => ?_)) hm
  by_cases h : x w = y <;> simp [h]

theorem Independent.group [DecidableEq D] {x : W → I → D → B} {K : I → D → Law B}
    (h : Independent p (fun w (j : I × D) => x w j.1 j.2) (fun j => K j.1 j.2)) :
    Independent p x (fun i => Law.array (K i)) := by
  intro g
  let F := fun y : I × D → B => ∏ i, g i (fun d => y (i,d))
  refine (h.image.mean F).trans ?_
  rw [← Law.array_factor (fun i => Law.array (K i)) g]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun y => congrArg (· * F y) ?_
  simp only [Law.array,Fintype.prod_prod_type]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
