module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Window.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Represented
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Local

/-! Match the magnetic reading isometry and the complete physical field image with normal translation covariance. -/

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

open MagneticNet (LocalEmbedding)
open UniqueCFT.Modular.Inclusion (Kinematics)

include r hS h hu hW ht he hg hη hc hL

set_option maxHeartbeats 1400000 in
theorem attachment (P : Physical.Frame («H» := H) Ω (localNet b hv htU) T C)
    (hm : Markov Q.toMeasure (info future) (info past) zeroRecord) :
    ∃ (M : MomentFamily 2) (D : JointDistribution 2 (Fin 2)) (hM : Reconstructs Q M D)
      (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (A : JointField 2 E (Fin 2)) (X : Equator.Projection.Entire.System A (windows (5/4)))
      (hl : A.IsLocal) (hw : A.Represents D)
      (j : space Q →ₗᵢ[ℂ] H) (I : E →ₗᵢ[ℂ] H),
      Arm.ReadingLaw ρ b Q π G hv htU j ∧
      (∀ y x, x ∈ Set.range j → (T).op (UniqueCFT.Geometry.Pulse.plane y) x ∈ Set.range j) ∧
      Nonempty (Kinematics (MagneticNet.ground X hl hw hM.2.2.2.1)) ∧
      LocalEmbedding (MagneticNet.ground X hl hw hM.2.2.2.1) P.model I ∧
      Set.range I = Set.range j ∧
      ∀ s x, I ((Transfer.translation X.regular X.adjoint hw hM.2.2.2.1).op (s,0,s) x) =
        (T).op (s,0,s) (I x) := by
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

  obtain ⟨I,hI',hrange,_,hnorm⟩ := Lift.physical hS hg hη hc hL hQ hline hM R.wick
    (P.location hB) P.model_vacuum X hl hw T P.covariant P.vacuum (spectrum b hW htU) P.clock
  refine ⟨M,D,hM,E,hE,hI,hC,A,X,hl,hw,Arm.j R.toRepresents,
    (Lift.cyclic C Ω (signal b hv htU f)).subtypeₗᵢ.comp I,
    Arm.reading_law r hS h hu hv ht he Y hf R.toRepresents,?_,
    MagneticNet.kinematics X hl hw hM,hI',hrange.trans (Arm.range_eq R.toRepresents hm).symm,hnorm⟩
  exact Arm.horizontal R fun y =>
    (Cone.Physical.translation_plane b hW htU (Divergence.Slice.chart y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null
end
