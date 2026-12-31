module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Adjoin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Layer

/-! Constant arrays are closed. Each block collects one
child of every kind, independently of the location of the
parent block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


namespace Bundle

variable {ι I E U : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedSpace ℝ E] in
def flat (ι E : Type) [NormedAddCommGroup E] : AddSubgroup (Sheet ι E) where
  carrier := {x | ∀ i j, x i = x j}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i j
    change x i + y i = x j + y j
    rw [hx i j,hy i j]
  neg_mem' := by
    intro x hx i j
    change -(x i) = -(x j)
    rw [hx i j]

theorem flat_closed : IsClosed (flat ι E : Set (Sheet ι E)) := by
  change IsClosed {x : Sheet ι E | ∀ i j, x i = x j}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact isClosed_eq (get (fun _ : ι => E) i).continuous (get (fun _ : ι => E) j).continuous

theorem flat_repeat (σ : ι → ι) (A : E →L[ℝ] U) (x : Sheet ι E) (hx : x ∈ flat ι E) :
    repeatAlong σ A x ∈ flat ι U :=
  fun i j => congrArg A (hx (σ i) (σ j))

namespace Blocks

variable (p : Blocks ι I) (L : I → E →L[ℝ] E)

theorem flat_advance (x : Sheet ι E) (hx : x ∈ flat ι E) : p.advance L x ∈ flat ι E := by
  intro i j
  rw [advance_apply,advance_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (L k) (hx _ _)

theorem sustains (d : Data E U) (he : ∀ j x, d.A j x = ∑ i, L i x) :
    Sustains (p.tower L d he) (flat ι E) (flat ι U) where
  read j := flat_repeat id (d.Q j)
  insert j := flat_repeat id (d.S j)
  forward j x hx := p.flat_advance L _ (flat_repeat id (d.S j) x hx)
  back j := flat_repeat p.parent (d.R j)
  menu := flat_repeat id d.J

end Blocks
end Bundle


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
