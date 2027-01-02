module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Torque.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Obstruction
import Mathlib.Tactic.Linarith

/-! Both rigid tests on a magnetic pair vanish at the true cluster. A nonzero force contradicts the stress coefficient, and zero force lets the antipodal torque sum close. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (Slice Acts Pair velocity exterior)
open Pulse (Place label)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {m : Fin 2} {z : Config 2 1} {y : Config 2 2} {R : Tensor} {i : Fin 2}
    {V : Family (Space G Δ)} {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


open NonGaussian (betaChi)
variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest}
    (s : System Q Δ) {k : ℕ} {q : ℝ}
    {v : Primary (magneticExtension (normalizedKernel Q)) Δ (q+1)}
local notation "A" => angles s.geometry.conformal s.geometry.bounded (q+1)
local notation "T" => panel A q v
local notation "P" => Flux.rows T

theorem two (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hk : 2 ≤ k) (hq : q = (k:ℝ)+1)
    (he : (A).C v = (q*(q+1)) • v) (hz : (A).Z v = 0)
    (hm : v.val ∈ Visibility.monochrome Q Δ) (hv : spatial G₀ Δ (-1) v.val = v.val) :
    Flux.Two G₀ Δ (q+1) P := by
  have h := Single.spectrum s hν hS hf hQ
  have H := Flux.of_panel s.geometry.conformal s.geometry.bounded he hz
  obtain ⟨J⟩ := Flux.representation s (Annulus.physical s hν hS hf hQ) H
  have hF (m : Fin 2) (p : Point 2) : Flux.Pair G₀ Δ (q+1) P m (fun _ => p) := by
    obtain ⟨u,ha⟩ := Flux.exists_action H J s.geometry.conformal s.geometry.bounded m
      (continuous_const (y := p))
    have hu : u = 0 := by
      by_contra hn
      obtain ⟨ho,hi⟩ := source s h hk hq he hz hv hm H ha hn
      exact Witness.no_identity s hν hS hf hQ ho hk m hi
    exact fun l _ hx => ha.vanish hu l hx
  refine ⟨hF,?_⟩
  intro m R hR
  obtain ⟨u,ha⟩ := Flux.exists_action H J s.geometry.conformal s.geometry.bounded m
    (Flux.smooth_velocity R 0).continuous
  have hd : 2 ≤ q+1 := by linarith only [hq,Nat.cast_nonneg (α := ℝ) k]
  exact vanish s h T H hd (Color.panel_mono s hm q) (hF m) hR ha
    (Shell.torque_even (s := s) (q := q) hv ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Torque
end
