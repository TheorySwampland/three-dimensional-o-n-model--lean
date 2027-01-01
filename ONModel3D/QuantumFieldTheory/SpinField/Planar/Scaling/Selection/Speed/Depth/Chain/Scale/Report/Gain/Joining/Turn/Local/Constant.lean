module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Site

/-! Repeat each parent's input across a constant sheet before taking the prescribed right inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Acceleration Acceleration.Bundle
open Letter.Period.Magnetic.Packing (Grid)
open scoped ENNReal

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    {d : Data (Sheet Site E) (Sheet Site W)}
    {s : W →L[ℝ] E} {q : E →L[ℝ] W} {a : Grid m → E →L[ℝ] E}

def constantSheet (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    W →L[ℝ] Sheet Site W :=
  linear (fun _ => ContinuousLinearMap.id ℝ W) zero_le_one
    (fun _ => ContinuousLinearMap.norm_id_le)

theorem constant_bound : ‖constantSheet W‖ ≤ 1 :=
  norm_linear _ _ _

theorem constant_flat (x : W) : constantSheet W x ∈ flat Site W :=
  fun _ _ => rfl

def pointInverse (d : Data (Sheet Site E) (Sheet Site W)) (j : ℕ) : W →L[ℝ] W :=
  (get (fun _ : Site => W) 0).comp ((d.R j).comp (constantSheet W))

theorem point_bound (j : ℕ) : ‖pointInverse d j‖ ≤ ‖d.R j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (d.R j (constantSheet W x)) 0).trans
    ((d.R j).le_of_opNorm_le_of_le le_rfl
      (by simpa using (constantSheet W).le_of_opNorm_le constant_bound x))

structure Rows (d : Data (Sheet Site E) (Sheet Site W))
    (q : E →L[ℝ] W) (s : W →L[ℝ] E) (a : Grid m → E →L[ℝ] E) : Prop where
  read : ∀ j, d.Q j = repeatAlong id q
  insert : ∀ j, d.S j = repeatAlong id s
  advance : ∀ j, d.A j = (lattice m).advance a
  stable : Sustains d (flat Site E) (flat Site W)

variable (h : Rows d q s a)
include h in
theorem Rows.row (j : ℕ) (x : Sheet Site W) (y : Site) :
    d.A j (d.S j (repeatAlong (lattice m).parent (pointInverse d j) x)) y =
      d.A j (d.S j (d.R j (constantSheet W (x y)))) y := by
  simp only [h.advance,h.insert,Blocks.advance_apply,repeat_apply,id_eq,Blocks.same]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (a i) (congrArg s
    (h.stable.back j _ (constant_flat (x y)) 0 ((lattice m).child i y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
