module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axial

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Pair

/-! Control the mixed second moment by the common reference spin pair and the two local forecast errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit axialUnit_exact)
open Magnetic.Word.Cube (Good)
open TreeJet.Replace (relocate)
open Survey (axis)
open Real
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical.Interaction
open scoped Classical Topology

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν} {C B η : ℝ}
    {x y : Site} {r n : ℕ} {F G X Y : Observable} {q : Spacing}

theorem mixed_bound (hν : IsFreeBoundaryState betaChi ν) (hc : Cube.Cost ν C)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (he : 0 ≤ η) (hu : η ≤ 1)
    (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hd : Disjoint (StatisticalMechanics.move x (box r)) (StatisticalMechanics.move y (box n)))
    (hf : Continuous F) (hf' : DependsOn F (box r : Set Site))
    (hg : Continuous G) (hg' : DependsOn G (box n : Set Site))
    (hx : Continuous X) (hx' : DependsOn X (box r : Set Site))
    (hy : Continuous Y) (hy' : DependsOn Y (box n : Set Site))
    (h₁ : Good r (predict r X) B) (h₂ : Good n (predict n Y) B)
    (h₃ : Good r (predict r F - predict r X) (B*η))
    (h₄ : Good n (predict n G - predict n Y) (B*η))
    (hxy : product ν x y X Y = 1) :
    |product ν x y F G - 1| ≤ 3*(C*B)^2*η := by
  rw [← hxy,project_both hν hr hd hf hf' hg hg',project_both hν hr hd hx hx' hy hy']
  have h₅ := Magnet.second hc hr h₃ x
  have h₆ := Magnet.second hc hn h₄ y
  rw [← mul_assoc] at h₅ h₆
  exact Meet.Calibration.compare (f := relocate x (predict r F)) (g := relocate y (predict n G))
    (mul_nonneg hC hB) he hu (Magnet.second hc hr h₁ x) (Magnet.second hc hn h₂ y) h₅ h₆

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
