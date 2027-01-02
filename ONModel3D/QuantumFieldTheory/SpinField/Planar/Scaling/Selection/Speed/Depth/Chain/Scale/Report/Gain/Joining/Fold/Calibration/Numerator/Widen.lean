module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Pressure.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.ExpansionRoom

/-! The actual occupied product commutes with widening of the whole packet, even for signed entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Finset Network Network.Flow Acceleration
open Support (Space Fiber Layout)
open Letter.Period.Magnetic
open Initial (Tested)
open Exterior (Reading Separate product_separate)
open Register (Packet support)
open Cluster (Scheme site)
open Translation.Reversal.Direct
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {D : Finset (Finset Site)} (g : Scheme F u r H δ m n)
    (η : Wide) (h : Packet H D)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

local notation "v₀" => r*(1/2+δ)
local notation "site₀" => site h
local notation "layout₀" => Stack.layout g h
local notation "lift₀" => Bundle.extend F r g.room

open Shield.Final.Frozen (Row)

theorem occupied_lift (x : ∀ i, Space F (v₀) r (site₀ i)) :
    (layout₀).product η g.protect g.small (fun i => lift₀ (site₀ i) (x i)) =
      lift₀ (Register.support D)
        ((Raise.occupied g h).product η g.protect (g.room.trans_lt g.small) x) := by
  refine N.ext fun f => ?_
  let R := (N.eval _).flip f
  have hR : Tested R := ⟨_,fun _ => rfl⟩
  have hp := lifted_separate g η h hR
  let Q := R.comp (lift₀ (Register.support D))
  have hQ : Tested Q := by
    unfold Q Bundle.extend Start.includeCell
    exact ⟨_,fun z => (N.eval_reindex _ _ z f)⟩
  have hq := product_separate (Raise.occupied g h) g.protect
    (g.room.trans_lt g.small) hQ η
  refine congrFun (hp.agree η hq fun w => ?_) x
  simp only [Q,ContinuousLinearMap.comp_apply,Bundle.extend,Start.includeCell_point,
    Layout.product_point]
  rfl

theorem occupied_row (y : Row F u r) (z : ∀ X, Space F (v₀) r X)
    (he : ∀ X ∈ D, lift₀ X (z X) = y X) :
    Stack.product g η h y = lift₀ (Register.support D)
      ((Raise.occupied g h).product η g.protect (g.room.trans_lt g.small)
        (fun i => z (site₀ i))) := by
  rw [Stack.product,← occupied_lift]
  exact congrArg ((layout₀).product η g.protect g.small)
    (funext fun i => (he _ (h.enumerate i).property).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
