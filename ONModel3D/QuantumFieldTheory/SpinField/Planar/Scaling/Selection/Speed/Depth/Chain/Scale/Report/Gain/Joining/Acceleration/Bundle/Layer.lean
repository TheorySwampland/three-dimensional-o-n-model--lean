module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Tower

/-! A layer on an array uses each child position separately.
The inverse repeats the same parent coordinate on all its
children. The two steps cancel without a boundary average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped ENNReal
variable {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C : ℝ}

variable {I : Type} [Fintype I] {b D γ : ℝ}

structure Blocks (ι I : Type) where
  parent : ι → ι
  child : I → ι → ι
  same : ∀ i x, parent (child i x) = x

namespace Blocks

variable (p : Blocks ι I) (L : I → E →L[ℝ] E)

def advance : Sheet ι E →L[ℝ] Sheet ι E := ∑ i, repeatAlong (p.child i) (L i)

theorem advance_apply (x : Sheet ι E) (y : ι) :
    p.advance L x y = ∑ i, L i (x (p.child i y)) := by
  rw [advance,_root_.sum_apply,lp.coeFn_sum]
  rw [Finset.sum_apply]
  rfl

variable (d : Data E U) (he : ∀ j x, d.A j x = ∑ i, L i x)

include he in
theorem cancel (j : ℕ) (x : Sheet ι U) (y : ι) :
    p.advance L (repeatAlong id (d.S j) (repeatAlong p.parent (d.R j) x)) y =
      d.A j (d.S j (d.R j (x y))) := by
  simp only [advance_apply,repeat_apply,id_eq,p.same,he]

def tower : Data (Sheet ι E) (Sheet ι U) where
  Q j := repeatAlong id (d.Q j)
  S j := repeatAlong id (d.S j)
  A _ := p.advance L
  R j := repeatAlong p.parent (d.R j)
  J := repeatAlong id d.J
  project j x := lp.ext (funext fun y => d.project j (x y))
  start x := lp.ext (funext fun y => d.start (x y))
  right j x := by
    refine lp.ext (funext fun y => ?_)
    rw [repeat_apply,id_eq,p.cancel L d he,d.right]

theorem lift_apply (j : ℕ) (x : Sheet ι U) (y : ι) :
    (p.tower L d he).lift j x y = d.lift j (x y) := by
  cases j with
  | zero => rfl
  | succ j => exact p.cancel L d he j x y

end Blocks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
