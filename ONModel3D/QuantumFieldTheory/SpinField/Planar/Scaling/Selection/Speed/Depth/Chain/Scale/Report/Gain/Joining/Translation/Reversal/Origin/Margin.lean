module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.MarginActivation

/-! Recover the same measured inverse row from an intermediate price before comparing it with the forward solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

variable {a b : Wide}

open Real (exp)

theorem margin_gathered (ha : η.val < b.val) (hb : b.val < θ.val)
    (hd : D.closed)
    (hr : Summable fun n => ‖t^n • (D.tighten ha hb).reverse x n‖) :
    D.lower ha.le ((D.tighten ha hb).gathered x t) = D.gathered x t := by
  have h : HasSum (fun n => t^n • D.reverse x n)
      (D.lower ha.le ((D.tighten ha hb).gathered x t)) := by
    refine (hr.of_norm.hasSum.mapL (D.lower ha.le)).congr_fun fun n => ?_
    rw [map_smul,D.margin_reverse ha hb x hd]
  exact h.tsum_eq.symm

theorem seed_lower (h : η.val ≤ b.val) (D : Record F W η θ B X)
    (f : Table.Map W) (y : N W) : N.eval _ y (D.seed f b) = N.eval _ (D.lower h y) f := by
  rw [lower,N.eval_push]
  refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
  rw [seed,Table.ofBound_apply,N.pull_apply,id_eq,max_eq_right (sub_nonneg.mpr h)]

theorem seed_gathered (ha : η.val < b.val) (hb : b.val < θ.val)
    (hd : D.closed)
    (hr : Summable fun n => ‖t^n • (D.tighten ha hb).reverse x n‖)
    (f : Table.Map W) :
    N.eval _ ((D.tighten ha hb).gathered x t) (D.seed f b) =
      N.eval _ (D.gathered x t) f := by
  rw [seed_lower ha.le,margin_gathered ha hb hd hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
