module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Geo.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Attachment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Lines
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular

/-! An opening of the thermal lattice net yields a geometric
realization. The magnetic field supplies the compressed exchange
relation and the modular symmetries on the physical Hilbert space. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (nested nested_le)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet RailMotion)
open UniqueCFT.Entropy.Sweep (PlanarRigid)

open Critical Critical.Interaction
open Equator.Contact.Outer.Multiply (Opens Lines)
open Recovery.Strong.Mesh (field)

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {t : ℕ → ℝ} {η c L : ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hg : Growth η c L) (hη : 0 < η) (hc : 0 < c) (hL : 0 < L)

local notation "htU" => ht.mono_left hu
local notation "hv" => nested_le U hW
local notation "H" => Hilbert b hv htU
local notation "Ω" => origin b hv htU
local notation "C" => time b hv htU
local notation "T" => Cone.Physical.translation b hW htU

local notation "N" => localNet b hv htU
local notation "R" => realize b hv htU
local notation "V" => nested U W

include r hS h hu hW ht he hg hη hc hL

set_option maxHeartbeats 1800000 in
theorem geo_of_open (hf : Strip.FilterEstimate) (hi : Opening.Expands r)
    (ho : Opens R N t) (hE : SeparatedProducts t R → PlanarRigid Ω N → Enlargement b Ω N t V) :
    ∃ P : Physical.Frame Ω N T C, TopologicalSpace.SeparableSpace H ∧ Nonempty (Geo b t U V P.model) := by
  have hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (b i)) U (𝓝 0) := by
    simpa only [he, inv_inv] using h.mass.mono_left hu
  have lines : Lines R t := lines_of_strip (hW := hW) (hf.exterior.strip b hW htU hm)
  have hgen : Generation t R := generation_of_open ho lines
  have hp : SeparatedProducts t R := products_of_open ho lines
  obtain ⟨P,ha,hs,hx⟩ := frame_of_generation b hW htU hm hf hgen
  have hmarkov := Opening.markov hS h (Guard.corner Current.bounded_twist)
  obtain ⟨M,D,hM,E,hE₀,hE₁,hE₂,A,X,haX,hw,j,I,hj,hspace,⟨K⟩,hL',hrange,hnorm⟩ :=
    Null.attachment r hS h hu hW ht he hg hη hc hL P hmarkov
  let := hE₀
  let := hE₁
  let := hE₂
  have l : Arm.Link ρ b Q π G hv htU j := by
    refine ⟨ha,hs,?_,hj.j_vacuum,hj.represented_along⟩
    exact fun hd hw hP hfit => hx.localized hd hw hP hfit
  have hmagn := Arm.Magnetic.magnetic r hS h hu hW ht he l hgen hi
  have hex := P.exchange K hL' hrange
  have hframes := Frame.physical r hS h hu hW ht he l hgen hi hp hex
  have hspec := Null.spectrum b hW htU
  have hmod := P.physical_modular ha hspec hmagn hframes hspace K hL' hrange hnorm
  obtain ⟨K'⟩ := P.kinematics hspec (swap_implements (hW := hW) (ht := htU) P)
    (swap_square (hW := hW) (ht := htU)) hmod
  exact ⟨P,hs,geometry (hW := hW) (ht := htU) P K' ha hs hx (hE hp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
