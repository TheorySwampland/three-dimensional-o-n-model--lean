module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Witness.Nonzero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Annulus.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import Mathlib.Tactic.Linarith

/-! A nontrivial odd higher derivative cannot act on one magnetic component at a true conformal cluster. Its Ward sum would erase the observed stress descendant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {m : Fin 2}
    {x : Config 2 2} {p : Point 2} {B : Tensor}
    {T : Family (Primary G Δ 3)} {Q : FieldLaw 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Stress.Insertion.Radial.Mirror (values)
open Selection.Network.Eliminate.Origin.Cap.Traction (exists_stress_of_scales)
open NonGaussian (betaChi)
variable (s : System Q Δ)
    {V : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {k : ℕ}

theorem obstruction (ht : Selection.Network.Eliminate.Origin.Cap.Traction.Stress s V)
    (hV : SpinTwo G₀ Δ (values V)) (hl : 1/2 < Δ) (hu : Δ < 1)
    (hk : Odd k) (m : Fin 2) : ¬ Dyad.Flat G₀ Δ k m := by
  intro h
  obtain ⟨u,hu',hm⟩ := raised s.geometry.conformal s.geometry.bounded hV m
  have hh := h probe probe_small.1 u hu'
  rw [Fin.sum_univ_two] at hh
  have hc := Ray.cancel (by linarith only [hu] : 0 < 3-2*Δ) (by linarith only [hl])
    base_ne coordinate_ne hk (local_smooth s.geometry.conformal u m 0)
    (local_smooth s.geometry.conformal u m 1) (first_match hm) (second_match hm) hh
  have he : 3 * profile (V 2 2).val m reference = 0 := by exact_mod_cast hc
  exact nonzero s ht hV (by linarith only [hl]) m
    ((mul_eq_zero.mp he).resolve_left (by norm_num))

include s in
theorem no_identity (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hk : Odd k) (hk' : 2 ≤ k) (m : Fin 2) : ¬ Pulse.Identity G₀ k m := by
  intro h
  have hs := Single.spectrum s hν hS hf hQ
  have hw := Annulus.physical s hν hS hf hQ
  obtain ⟨a⟩ := Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.sample hν hS hf hQ s
  obtain ⟨T,ht,hT⟩ := exists_stress_of_scales hν hS hf hQ
    (Selection.Meet.Restart.scales s.covariance) s
  exact obstruction s ht hT hw.lower hs.small hk m
    (Dyad.flat s.geometry.conformal s.geometry.bounded h hk hk'
      (Dyad.centered s hs a) hw.lower)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
