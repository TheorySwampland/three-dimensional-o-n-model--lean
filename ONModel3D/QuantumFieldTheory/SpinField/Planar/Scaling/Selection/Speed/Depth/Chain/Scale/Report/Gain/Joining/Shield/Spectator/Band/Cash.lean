module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Response

/-! Extract the test on the incoming letter before summation. The two prices cancel exactly on point masses, including every marked compensated coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Precision.Seed (Bare)
open Acceleration.Start (Channel damp_loss measurable_damp factor factor_one
  drop drop_bound includeCell includeCell_bound)
variable {η : Wide} {B K L : ℝ} {x y : ℝ → Space F v r {i}}

variable (D : Bare F u r {i} η θ B) (hw : θ.val < χ.val) (hv : v ≤ u)
    (m : Space F v r {i}) (f : Table.Map (Fiber F u r {i}))

def cash :=
  N.pull (enlarge F r i hv) (fun z => damp F (χ.val-θ.val) z.val)
    measurable_subtypeVal.subtype_mk ((measurable_damp ..).comp measurable_subtypeVal)
    zero_le_one (fun _ => damp_bound _ (sub_nonneg.mpr hw.le) _) f

theorem cash_at (z : Fiber F v r {i}) :
    Slot.price F χ.val z.val * cash hw hv f z =
      Slot.price F θ.val z.val * f (enlarge F r i hv z) := by
  change Slot.price F χ.val z.val * (damp F (χ.val-θ.val) z.val * f (enlarge F r i hv z)) = _
  rw [← mul_assoc,price_damp,sub_sub_cancel]

theorem cash_eval :
    N.eval _ (direct F r i hw hv m) f = N.eval _ m (cash hw hv f) := by
  rw [direct,ContinuousLinearMap.comp_apply,includeCell,drop,N.eval_reindex,N.eval_push]
  refine congrArg (N.eval _ m) (Table.ext fun z => ?_)
  rw [N.pull_apply,N.pre_apply]
  rfl

def charge (j : ℕ) :=
  (localRow D hw hv j).testTable (N.pre Prod.snd measurable_snd f)

theorem charge_at (j : ℕ) (z : Fiber F v r {i}) :
    Slot.price F χ.val z.val * charge D hw hv f j z =
      Slot.price F θ.val z.val *
        N.eval _ (D.run θ j (enlarge F r i hv z)) (N.pre Prod.snd measurable_snd f) := by
  change Slot.price F χ.val z.val *
    N.eval _ (damp F (χ.val-θ.val) z.val • D.run θ j (enlarge F r i hv z)) _ = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,← mul_assoc,price_damp,sub_sub_cancel]

theorem charge_eval (j : ℕ) :
    N.eval _ (localStep D hw hv j m) f = N.eval _ m (charge D hw hv f j) :=
  localStep_eval D hw hv j m f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
