module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Room

/-! Carry every exterior color through the central dilation used for the actual field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Layout Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Packet.Sensor (D)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Bump (mesh)
open Visit (radius)
variable {κ : Type} {F : Frame κ} {m M N n : ℕ} (d : ℝ)

def outside (M : ℕ) := {x : Point 2 | (M:ℝ)+1/2 < ‖x‖}

def channel (N : ℕ) (f : SpinTest 2) (j : Fin 2) : RealTest :=
  placeTest d (Recovery.Letter.Bump.mesh N) 0 (channels f j)

theorem channel_value (N : ℕ) (f : SpinTest 2) (j : Fin 2) (ω : Field 2) :
    ω (componentTest j (channel d N f j)) = D d N ω (componentTest j (channels f j)) := by
  let i : ↥(box N) := ⟨0,mem_box_norm.mpr (by rw [norm_zero]; positivity)⟩
  have ht : (D d N ω).comp (Reference.translate i.val) = D d N ω := by
    apply ContinuousLinearMap.ext
    intro g
    change D d N ω (Reference.translate 0 g) = _
    refine congrArg (D d N ω) (SchwartzMap.ext fun x => ?_)
    simp [Reference.translate,SchwartzMap.compSubConstCLM_apply]
    exact congrArg g (sub_zero x)
  have he := Letter.Packet.Sensor.placed d N i (channels f j) j ω
  rw [ht,Recovery.Letter.Restart.tile,show i.val = 0 from rfl,map_zero,smul_zero] at he
  exact he.symm

theorem trace (f : Window (outside M)) (N : ℕ) (j : Fin 2) {x : Point 2}
    (hx : x ∈ tsupport ⇑(channel d N f.val j)) :
    ∃ y ∈ tsupport ⇑f.val, ‖x‖ = (Recovery.Letter.Bump.mesh N).val * ‖y‖ := by
  have hc := hasCompactSupport_projectTest f.property.1 j
  obtain ⟨y,hy,rfl⟩ := placeTest_support d (Recovery.Letter.Bump.mesh N) 0 hc hx
  refine ⟨y,tsupport_projectTest_subset (N := 2) j f.val hy,?_⟩
  dsimp only
  rw [add_zero,norm_smul,Real.norm_of_nonneg (Recovery.Letter.Bump.mesh N).property.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
