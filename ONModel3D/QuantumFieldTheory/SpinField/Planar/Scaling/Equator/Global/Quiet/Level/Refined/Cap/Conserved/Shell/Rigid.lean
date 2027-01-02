module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Removal

/-! On a single conformal cluster, vanishing of the two-point rigid charges already implies vanishing of the rigid charge against all magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter
open Stress (Tensor magneticExtension radialCut)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective frame_good size_frame)
open Stress.WardFlux (radialFactor gate gate_smooth)
open Stress.WardFlux.Single (bell Captures interior_bell)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open StressTensor.Unitarity (Angular)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {B : Tensor} {n : ℕ} {a b : Fin 3}
    {x y : Point 2} {z : Config 2 n}
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary (magneticExtension (normalizedKernel Q)) Δ d
local notation "T₀" => Triple.Space (Primary (magneticExtension (normalizedKernel Q)) Δ d)
variable (s : System Q Δ)


open NonGaussian
open Stress.Insertion.Radial.Mirror (RigidZero)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem rigid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) {q : ℝ} {k : ℕ} (hq : q = (k:ℝ)+2)
    (v : Primary G₀ Δ (q+1))
    (he : (angles s.geometry.conformal s.geometry.bounded (q+1)).C v = (q*(q+1)) • v)
    (hz : (angles s.geometry.conformal s.geometry.bounded (q+1)).Z v = 0)
    (ht : Flux.Two G₀ Δ (q+1) (fun i j =>
      (panel (angles s.geometry.conformal s.geometry.bounded (q+1)) q v i j).val)) :
    RigidZero G₀ Δ (fun i j =>
      (panel (angles s.geometry.conformal s.geometry.bounded (q+1)) q v i j).val) := by
  have h := Single.spectrum s hν hS hp hQ
  have hw := Annulus.physical s hν hS hp hQ
  have H := Flux.of_panel s.geometry.conformal s.geometry.bounded he hz
  obtain ⟨J⟩ := Flux.representation s hw H
  intro n l
  exact Flux.rigid s.geometry.conformal s.geometry.bounded H
    (central (s := s) h hq he hz H J ht) l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
