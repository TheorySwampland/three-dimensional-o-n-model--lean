module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.VisitLimit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Order

/-! Axial bounds for the one-visit coefficient. The same mirror order
as for the first two harmonics controls both norms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

variable {P : Site → ℝ}

theorem IsVisit.mirrorOrder (hP : IsVisit betaChi P) : Charge.HasMirrorOrder P :=
  hP.mirror_le

theorem IsVisit.axis_le (hP : IsVisit betaChi P) {u : ℕ} {z : Site}
    (h : (∑ i, (z i).natAbs) ≤ u) : P (Pi.single 0 (u : ℤ)) ≤ P z :=
  hP.mirrorOrder.axis_le h

theorem IsVisit.le_axis (hP : IsVisit betaChi P) {v : ℕ} {x : Site}
    (h : (v : ℝ) ≤ ‖x‖) : P x ≤ P (Pi.single 0 (v : ℤ)) :=
  hP.mirrorOrder.le_axis h

theorem IsVisit.axial_antitone (hP : IsVisit betaChi P) :
    Antitone (fun r : ℕ => P (Pi.single 0 (r : ℤ))) :=
  hP.mirrorOrder.antitone

theorem IsVisit.le_axis_coord (hP : IsVisit betaChi P) (x : Site) (i : Fin 3) :
    P x ≤ P (Pi.single 0 ((x i).natAbs : ℤ)) :=
  hP.mirrorOrder.le_axis_coord x i

theorem IsVisit.le_one (hP : IsVisit betaChi P) (x : Site) : P x ≤ 1 := by
  have h := hP.le_axis (v := 0) (x := x) (by simp)
  simpa only [Nat.cast_zero,Pi.single_zero,hP.root Threshold.betaChi_pos] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
