module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Calm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Reading

/-! Every spacetime built on a calm thermal mesh carries both the magnetic system and the local axial stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Projection.Gevrey (windows)
open Equator.Rigid.Special.Axis
open Equator.Loop.Time.Light.Plane (nested_le rectangle)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Magnetic (info)
open Recovery.Plane (space past future)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Separation.Boundary (Markov)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation)
open Surface.Lift (Cut)
open scoped Topology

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

open Scalar.Ambient
open Scalar.Ambient.Wave (Layout)

include r hS h hu hW ht he hg hη hc hL

set_option maxHeartbeats 1400000 in
theorem physical_surface (P : Physical.Frame («H» := H) Ω (localNet b hv htU) T C)
    (X₀ : Spacetime P.model) : PhysicalSurface S Q := by
  have hQ : Q ∈ Reheat.family S := ⟨b,a,z,h⟩
  have hline : Strict (line Q) η := Reheat.Axis.strict (h.strict hS hg hη hc hL)
  obtain ⟨M,D,hM⟩ := family_reconstructs hS hQ
  obtain ⟨Y⟩ := Reheat.Axis.traces hS hg hη hc hL hQ hline hM.1
  have hfit := Surface.Slab.available r hS h hg hη hc hL he Y
  obtain ⟨f,hf⟩ := choose_readings Y hfit
  obtain ⟨J,R⟩ := represents_all r hS h hu hW ht he Y hf hQ
  have hB := signal_local b hv htU hf.fits
  obtain ⟨E,hE,hI,hC,A,hr,ha,hl,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  have X := Reheat.Axis.magnetic_system hS hQ hline hM hr ha hw

  obtain ⟨I,hI',_⟩ := Lift.embedding hS hg hη hc hL hQ hline hM R.wick
    (P.location hB) P.model_vacuum X hl hw
  refine ⟨E,hE,hI,hC,MagneticNet.ground X hl hw hM.2.2.2.1,
    ⟨H,_,_,_,P.model,(Lift.cyclic C Ω (signal b hv htU f)).subtypeₗᵢ.comp I,⟨X₀⟩,hI'⟩,
    Reheat.Axis.magnetic_pulses hM hl hw X,?_⟩
  intro K L d hL' hd _ hQ' F hF he' B D hD hb hb'
  subst F
  obtain ⟨Z⟩ := Wave.cost hS hg hη hc hL hQ hQ' hd hL'
  have q : Layout P.model C (plane b hW htU) (signal b hv htU f) :=
    ⟨R.wick.clock,R.shifts,P.location hB,T,P.covariant,P.vacuum,translate_op b hW htU⟩
  exact Wave.reading Z R q X₀ B hD he' hb hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null
end
