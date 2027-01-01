module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Payment

/-! Install the scale multiplier and the per-component share directly into the two-stage ledger. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas Translation.Vacuum
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u : Finset (Object (Cell (n*b)))} {i : Finset (Cell (n*b))}

variable {C D R : ℝ} {k : ℕ}

def invoice (a : Anchor (n*b)) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)
    (h : Price n b ha hb k C D) {B E Y : ℝ}
    (hc : Capacity n b A B E Y (multiplier D R)) :=
  (route a hb ha).sizing hn hb' hA hc (rate k) (share C D) (4*(k:ℝ))
    (fun _ hu => route_price a hb h hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
