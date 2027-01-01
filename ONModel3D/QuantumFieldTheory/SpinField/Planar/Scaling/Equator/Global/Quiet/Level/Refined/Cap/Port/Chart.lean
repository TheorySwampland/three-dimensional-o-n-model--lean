module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Trial.Regular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! In a common disk frame the change of variables on test functions is onto, and the exterior of the disk is exactly the normalized exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open NonGaussian (betaChi)
open Scalar (generators generated Placement Acts)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate conjugate_mul)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
open Pose (near)
open Fast (vector)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {B A : VonNeumannAlgebra H}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Ω x y : H} {F : H → ℝ}
local notation "L" => generated (generators j c)
local notation "P" => planeNet G.net

theorem coordinates (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) (a : Test Q c) :
    (near d w hR a).f = Disk.centreTest Δ w hR a.f := by
  refine SchwartzMap.ext fun x => ?_
  change Disk.stretch Δ hR (Relocate.shift w a.f) x = _
  rw [Disk.stretch_apply,Relocate.shift_apply,Disk.centreTest_apply]

theorem onto (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) :
    Function.Surjective (near d w hR) := by
  intro a
  let b := a.resize d.scales (inv_pos.mpr hR)
  have he : (b.offset d.conformal (-w)).offset d.conformal w = b := by
    refine Test.ext (SchwartzMap.ext fun x => ?_)
    change Relocate.shift w (Relocate.shift (-w) b.f) x = _
    have ht : planeLift (-w) = -planeLift w := by
      ext i
      fin_cases i <;> simp [planeLift]
    rw [Relocate.shift_apply,Relocate.shift_apply,ht,← sub_eq_add_neg,add_sub_cancel_right]
  exact ⟨b.offset d.conformal (-w),by rw [near,he]; exact a.undo d.scales hR⟩

theorem dilated (w : ℂ) (hR : 0 < R) (x : Point 2) :
    R < radius (R • x + planeLift w - planeLift w) ↔ 1 < Cayley.height x := by
  rw [add_sub_cancel_right,Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_smul hR.le,lt_mul_iff_one_lt_right hR,
    ← Stress.Geometry.interaction_radius,Cayley.height]
  have hx : 0 ≤ radius x := Real.sqrt_nonneg _
  exact ⟨fun h => by nlinarith only [h],fun h => by nlinarith only [hx,h]⟩

theorem far (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) :
    Far (near d w hR a) ↔ Trial.Away w R a := by
  constructor
  · intro h x hx
    let f := (near d w hR a).f
    have hp : a.f = Stress.Multiple.Expansion.Window.placeTest Δ ⟨R,hR⟩ (planeLift w) f := by
      refine SchwartzMap.ext fun y => ?_
      rw [Stress.Multiple.Expansion.Window.placeTest_apply]
      change _ = R^(Δ-3) * (near d w hR a).f (R⁻¹ • (y-planeLift w))
      rw [coordinates,Disk.centreTest_apply,smul_inv_smul₀ hR.ne',sub_add_cancel,
        mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hR _).ne']
    rw [hp] at hx
    obtain ⟨y,hy,rfl⟩ := Stress.Multiple.Expansion.Window.placeTest_support Δ ⟨R,hR⟩
      (planeLift w) (near d w hR a).support hx
    exact (dilated w hR y).mpr (h _ hy)
  intro h y hy
  have hx := (a.shifted_support (w := w) (Cayley.resize_support d hR hy))
  exact (dilated w hR y).mp (h _ hx)

theorem chart (g : Placement G j U d k) (w : ℂ) (hR : 0 < R) :
    ∃ V : Motion H, Acts (generators j c) G.vacuum U V ∧
      conjugate V (G.net.cut 0) = P (ball w R) ∧
      ∀ a : Test Q c, V (j (transform d (near d w hR a)).wave) = j a.wave := by
  obtain ⟨u,hu,hm,hj⟩ := g.invert one_pos
  obtain ⟨v,hv,hn,hi⟩ := Pose.move g w hR
  refine ⟨v*u,hv.mul (Scalar.inversion k g.sign hu d Cayley.pole Cayley.positive hj),
    by rw [conjugate_mul,hm,hn],fun a => ?_⟩
  change v (u (j _)) = _
  rw [hj]
  exact (congrArg (fun x => v (j x))
    ((near d w hR a).circle_twice d Cayley.pole Cayley.positive)).trans (hi a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
