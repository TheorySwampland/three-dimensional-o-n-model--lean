module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Physics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Chart

/-! Identify the physical and planar unit disk before transporting modular times. The same standard subspace then supplies admissibility for every positive energy eigenvector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Physics

open Critical Critical.Interaction Filter MeasureTheory Set Metric
open Planar.Recovery.Plane (space)
open Scalar (generated generators Placement Test)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open Rigid.Special.Axis.Dilation (Space Speed Dilates dilation)
open Thermal.Dose.Transport.Physical (scaling inversion disk disc Stage Heated radial unitRadial)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Equator.Loop.Time
open Selection.Letter.Packet.Field
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Q : FieldLaw 2} {c Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H} {e : Scalar.Law Q c Δ}

open UniqueCFT.Modular (Cyclic standard unitary)
open UniqueCFT.Geometry.Wedge (conjugate)
open Thermal.Dose.Transport.Physical (disk_dilate disk_standard)
open Real (log exp)
variable (a : Physics G j e)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {d r : ℝ} {z : H} {X : ℝ → H}
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "K₁" => generated (generators j c)
local notation "J₁" => inversion a.speed
local notation "L₁" => scaling a.speed
local notation "B₁" => heat a.spaceAction.clock
local notation "E₁" => standard u v
local notation "E₂" => standard (And.left a.reading.disk) (And.right a.reading.disk)
local notation "A₁" => radial (inversion a.speed) (scaling a.speed) (heat a.spaceAction.clock)
local notation "U₁" => unitRadial (inversion a.speed) (scaling a.speed) (heat a.spaceAction.clock)

theorem unit : Reading D₁ G.vacuum J₁ L₁ B₁ := by
  rw [Coefficient.disk_eq,← a.disk_net]
  exact a.reading

theorem same_standard {B C : VonNeumannAlgebra H} {Ω : H}
    (h : Cyclic B Ω) (h' : Cyclic B.commutant Ω)
    (g : Cyclic C Ω) (g' : Cyclic C.commutant Ω)
    (he : B = C) : standard h h' = standard g g' := by
  subst C
  rfl

theorem standard_eq : E₁ = E₂ :=
  same_standard _ _ _ _ ((Coefficient.disk_eq G 1).trans (a.disk_net 1).symm)

theorem admissible (hΩ : ‖G.vacuum‖ = 1) (hd : 0 < d)
    (he : U₁ z = exp (-d) • z) : Observer.Admissible J₁ L₁ B₁ E₁ z := by
  rw [a.standard_eq u v]
  exact Observer.admissible a.spaceAction a.speed a.disk_net a.stage a.reading a.heated hΩ hd he

include a in
theorem cyclic (hr : 0 < r) :
    Cyclic (planeNet G.net (ball 0 r)) G.vacuum ∧
      Cyclic (planeNet G.net (ball 0 r)).commutant G.vacuum := by
  rw [Coefficient.disk_eq]
  exact disk_standard a.speed hr

theorem disk_scale (hr : 0 < r) :
    conjugate (L₁ (log r)) D₁ = planeNet G.net (ball 0 r) := by
  rw [Coefficient.disk_eq,disk_dilate a.speed a.spaceAction,mul_one,Real.exp_log hr,
    Coefficient.disk_eq]

theorem zero (hr : 0 < r) (f : Test Q c) :
    L₁ (log r) (j (Pose.near e 0 hr f).wave) = j f.wave := by
  have hh := a.clock 0 ⟨r,hr⟩ f
  change a.time.op (plane 0) (L₁ (log r) (j (Pose.near e 0 hr f).wave)) = _ at hh
  rw [show plane (0:ℂ) = 0 by rfl,a.time.zero] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Physics
end
