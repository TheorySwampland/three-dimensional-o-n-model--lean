module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Recover the actual terminal radius and exact time of the high-scale exchange on a cut arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet.Adjust (Geometry)
open Lag.Band (Cut rung)
open Lag.Axis (scale)
open scoped Classical

variable {κ A : Type} [Fintype A] {m N j B n i g d : ℕ} {R ρ r : Spacing}
    {F : Flow.Frame κ} {b : Book κ} {K : Channel (width m) A} {ε : ℝ}

theorem step_bounds (hm : F.period = width m) (hr : F.ratio.val = B)
    (h : Cut F d j i n) :
    let r := scale F (i+n*F.long) j
    (j:ℝ)^d ≤ r.val ∧ r.val ≤ B*(j:ℝ)^d ∧
    (B:ℝ)^n*r.val ≤ (width m:ℝ)^j ∧
    (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j ∧
    (4*i+1 ≤ j → Relay.Positive.Scale m j (Layout.level F.ratio r n)) := by
  intro r
  have hu := (h.volume (Fin.last n)).2
  rw [hm] at hu
  refine ⟨h.start.2,h.stop.le.trans_eq (by rw [hr]),?_,hu,?_⟩
  · rw [← hr]
    exact hu
  intro hi
  have hh := Lag.Band.level_eq F i j n (Fin.last n)
  rw [Fin.val_last,Lag.Band.last] at hh
  rw [show Layout.level F.ratio r n = _ from hh]
  exact Relay.Positive.scale (i := i) (Nat.one_lt_cast.mp (F.period_gt.trans_eq hm))
    (by omega) (by rw [Lag.Band.scale_div,hm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
