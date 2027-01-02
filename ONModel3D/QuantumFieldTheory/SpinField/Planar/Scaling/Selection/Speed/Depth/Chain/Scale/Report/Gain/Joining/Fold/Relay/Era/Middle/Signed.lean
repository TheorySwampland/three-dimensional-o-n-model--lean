module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Recent
import Mathlib.Tactic.Ring

/-! Read the final two physical radii of a nonempty segment at their actual signed scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network
open Lag.Axis (scale)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp log)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j d N B m k i n : ℕ} {v : ℤ}

variable (u : Segment F d j J k v)
namespace Segment


variable {ρ₀ : Spacing}

theorem signed (hr : ρ₀.val = F.period^v) :
    Signal.step F j * Layout.level F.ratio u.entrance u.n = ρ₀ := by
  apply Subtype.ext
  change (F.period^j)⁻¹*(F.ratio.val^u.n*u.entrance.val) = ρ₀.val
  rw [mul_comm (F.ratio.val^u.n),u.label,hr,mul_comm (F.period^v),
    inv_mul_cancel_left₀ (pow_pos F.period_pos j).ne']

theorem smaller (hr : ρ₀.val = F.period^v) (hm : 1 ≤ k) :
    (Signal.step F j * Layout.level F.ratio u.entrance (u.n-1)).val =
      ρ₀.val/F.ratio.val := by
  have hn : 1 ≤ u.n := hm.trans u.keep
  rw [eq_div_iff F.ratio.property.ne', ← u.signed hr]
  change (F.period^j)⁻¹*(F.ratio.val^(u.n-1)*u.entrance.val)*F.ratio.val =
    (F.period^j)⁻¹*(F.ratio.val^u.n*u.entrance.val)
  have hv : F.ratio.val^(u.n-1)*F.ratio.val = F.ratio.val^u.n := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [← hv]
  ring

end Segment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
