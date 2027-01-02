module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Measured.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Windows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Apply
import Mathlib.Tactic.NormNum

/-! On the actual sample use the same projected observer for the modular comparison, its imaginary periods and the logarithmic estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
open Scalar (generated generators)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T b δ i o ρ : ℝ}
    {z : ℝ × ℝ} {w : ℂ} {e : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M₀" => Table.net G z
local notation "K₀" => generated (generators j c)

variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (s : Radial.System Q Δ) (A : Cone.Physics G j e)
    (rec₀ : Echo.Sample G j e hΔ hT x z t)

include hν hS hp hQ hn s A rec₀

theorem comparison (hP : Pair M₀ (radius z) w b δ i o)
    (ha : Select.Aligned (radius z) t (ball w b))
    (hρ : ρ ∈ Icc (2/5:ℝ) (11/5)) (hb : Placed z w b ρ) :
    Trial.Compared G j e hΔ hT z t w b ρ i o := by
  let : CompleteSpace K₀ := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  have h := Plane.Vertex.joint s hν hS hp hQ
  obtain ⟨P⟩ := Mode.extend s e j hν hS hp hQ
  obtain ⟨U,k,g,hg,_,f⟩ := rec₀.record.sample.frame
  have hs := rec₀.record.sample.state.scale
  have hh := rec₀.kept
  unfold Table.net at hh
  rw [Scalar.position hs,smul_zero] at hh
  have hk := Pose.polar_one g (mul_pos hs (by norm_num : (0:ℝ)<6)) hh
  have hΩ := (f _ hs).2.vacuum
  obtain ⟨X,hX⟩ := Observer.family P (mul_pos hs hP.target.positive)
    (Pose.physical hν hS hp hQ hn rec₀ hP ha)
  let u := A.unit.disk.1
  let v := A.unit.disk.2
  have ht := Twist.Accuracy.periodic hν hS hp hQ hn rec₀ hP ha A u v P g hg hk h hX
    (fun a ha => (f a ha).2)
  have hw := Coefficient.windows hν hS hp hQ hn rec₀ hP ha A u v P g hg hk h hX
    (fun a ha => (f a ha).2)
  exact Ward.Measured.trial hν hS hp hQ hn rec₀ hP ha u v A.speed A.spaceAction A.unit P h
    (A.action g hg) hX (fun _ hd _ _ he => A.admissible u v hΩ hd he) ht hw
    A.time_real A.stage A.open_net A.source A.dilation_net hρ hb

theorem charged : Charge G x z t := by
  let : CompleteSpace K₀ := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  refine Trial.charge rec₀ fun _ _ _ hρ _ hb _ ha _ _ _ hP => ?_
  exact comparison hν hS hp hQ hn s A rec₀ hP ha hρ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
end
