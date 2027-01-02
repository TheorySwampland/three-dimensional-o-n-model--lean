module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Delay

/-! The physical period matrix acts on the left of each insertion. It commutes with both the change of discount and the delayed shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024


variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}


local notation "Op" => G →L[ℝ] G
local notation "Col" => Flow.Column X G
local notation "Line" => Flow.Seq (Flow.Column X G)


def act (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (G →L[ℝ] G) →L[ℝ] Flow.Seq (Flow.Column X G) →L[ℝ] Flow.Seq (Flow.Column X G) :=
  Lag.Clock.lift (ContinuousLinearMap.compL ℝ X G G)

theorem act_apply (M : Op) (p : Line) (i : ℕ) :
    act X M p i = M.comp (p i) := rfl

theorem act_one : act X (1 : Op) = 1 := by
  refine ContinuousLinearMap.ext fun p => Flow.Seq.ext fun i => ?_
  rfl

theorem scale_act (h : Price θ k) (M : Op) (p : Line) :
    scale h (act X M p) = act X M (scale h p) := by
  refine Flow.Seq.ext fun i => ?_
  rw [scale_apply,act_apply,act_apply,scale_apply,ContinuousLinearMap.comp_smul]

theorem push_act (θ : ℝ) (M : Op) (p : Line) :
    push θ (act X M p) = act X M (push θ p) := by
  refine Flow.Seq.ext fun i => ?_
  cases i with
  | zero => rw [push_zero,act_apply,push_zero,ContinuousLinearMap.comp_zero]
  | succ i => rw [push_succ,act_apply,act_apply,push_succ,ContinuousLinearMap.comp_smul]

variable {M : Family ℕ X (G →L[ℝ] G)} {P : Family ℕ X (Flow.Seq (Flow.Column X G))}

theorem exchange (L : (Line) →L[ℝ] Line)
    (he : ∀ (a : Op) (p : Line), L (act X a p) = act X a (L p)) :
    Close l w (Move.read L (Series.product (act X) M P))
      (Series.apply (Move.read (act X) M) (Move.read L P)) := by
  refine Close.of_diag fun s n x => ?_
  change L (Series.product (act X) M P s n (fun _ => x)) = _
  rw [Series.diag,map_sum,Series.apply,Series.diag]
  exact sum_congr rfl fun _ _ => he _ _

theorem front (h : Price θ k) (hw : PositiveScale l w)
    (hm : Modulo l w v (Move.read (Fold.advance k) P) (Series.product (act X) M P)) :
    Modulo l w v (Move.read (push θ) (Move.read (scale h) (Move.read (Fold.advance k) P)))
      (Move.read (push θ) (Series.apply (Move.read (act X) M) (Move.read (scale h) P))) :=
  Move.read_modulo _ hw ((Move.read_modulo _ hw hm).trans
    ((exchange _ (scale_act h)).modulo v))

theorem back (h : Price θ k) (hw : PositiveScale l w)
    (hm : Modulo l w v P (Series.product (act X) M (Move.read (Fold.advance k) P))) :
    Modulo l w v (Move.read (push θ) (Move.read (scale h) P))
      (Series.apply (Move.read (act X) M)
        (Move.read (push θ) (Move.read (scale h) (Move.read (Fold.advance k) P)))) := by
  let L : (Line) →L[ℝ] Line := (push θ).comp (scale h)
  have he (a : Op) (p : Line) : L (act X a p) = act X a (L p) := by
    rw [ContinuousLinearMap.comp_apply,scale_act,push_act]
    rfl
  exact (Move.read_modulo L hw hm).trans ((exchange L he).modulo v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
