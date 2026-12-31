module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Tower
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Adjoin the space of connected supports with more than
one cell to the single-cell tower. A linear input in that
space can register in either output sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


open ContinuousLinearMap (fst snd inl)
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ : ℝ} {M : ℕ}

namespace Data

variable (d : Data E U) (T : ℕ → V →L[ℝ] E × V)

def adjoin : Data (E × V) U where
  Q j := (d.Q j).comp (fst ℝ E V)
  S j := (inl ℝ E V).comp (d.S j)
  A j := (inl ℝ E V).comp ((d.A j).comp (fst ℝ E V)) + (T j).comp (snd ℝ E V)
  R := d.R
  J := (inl ℝ E V).comp d.J
  project := d.project
  start := d.start
  right j x := by
    change d.Q (j+1) (((d.A j (d.S j (d.R j x)),0) + T j 0).1) = x
    rw [map_zero,add_zero]
    exact d.right j x

theorem adjoin_apply (j : ℕ) (x : E × V) :
    (d.adjoin T).A j x = (d.A j x.1,0) + T j x.2 := rfl

theorem adjoin_lift (j : ℕ) (y : U) :
    (d.adjoin T).lift j y = (d.lift j y,0) := by
  cases j with
  | zero => rfl
  | succ j =>
    change (d.A j (d.S j (d.R j y)),0) + T j 0 = _
    rw [map_zero,add_zero]
    rfl

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
