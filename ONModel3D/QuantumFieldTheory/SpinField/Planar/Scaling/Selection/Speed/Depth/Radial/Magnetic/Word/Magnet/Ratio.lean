module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Pair

/-! The same predicted marker is used on either end of the physical reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

theorem ratio (hν : IsFreeBoundaryState betaChi ν) (hc : Cube.Cost ν C)
    (hC : 1 ≤ C) (hn : 1 ≤ N) (hd : 16*N ≤ D)
    (hF : Continuous F) (hFs : DependsOn F (box N : Set Site))
    (hu : u = pair ν F F D) (hb : 0 < b)
    (hX : Continuous X) (hXs : DependsOn X (box N : Set Site))
    (hY : Continuous Y) (hYs : DependsOn Y (box N : Set Site))
    (hp : pair ν X Y D = 1)
    (hx : Good N (predict N X) B) (hy : Good N (predict N Y) B)
    (hfx : Good N (b⁻¹ • predict N F - predict N X) (B * η))
    (hfy : Good N (b⁻¹ • predict N F - predict N Y) (B * η))
    (hB : 0 ≤ B) (he : 0 ≤ η) (he' : η ≤ 1)
    (hs : 3*(C*B)^2*η ≤ 1/2) :
    Ratio (√u) b (3*(C*B)^2*η) := by
  have h₁ := initial hc hn hx
  have h₂ := second hc hn hy (axis D)
  have h₃ := initial hc hn hfx
  have h₄ := second hc hn hfy (axis D)
  rw [← mul_assoc] at h₃ h₄
  rw [← unchanged hν hn hd hX hXs hY hYs] at hp
  rw [← unchanged hν hn hd hF hFs hF hFs] at hu
  have h₅ := Meet.Calibration.ratio_pair
    (f := predict N F) (g := fun σ => predict N F (StatisticalMechanics.shift (axis D) σ))
    (L := 0) hb (mul_nonneg (zero_le_one.trans hC) hB) he he' h₁ h₂ h₃ h₄
    (by change |pair ν _ _ D - 1| ≤ _; rw [hp,sub_self,abs_zero,zero_mul])
    (by rwa [add_zero]) hu
  rwa [add_zero] at h₅

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
