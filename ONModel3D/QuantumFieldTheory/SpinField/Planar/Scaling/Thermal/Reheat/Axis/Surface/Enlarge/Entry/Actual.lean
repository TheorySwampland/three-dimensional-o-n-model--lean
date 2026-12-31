module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Ramp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Represented
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Collar
import Mathlib.Tactic.Linarith

/-! Obtain the two face and ring controls for the sampled thermal windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open Filter MeasureTheory Critical StatisticalMechanics.PhaseDiagram UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer (sites sites_disjoint sites_mono)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Opening (Transports)
open scoped Topology
open Recovery.Cell (measurable_read)
open Surface.Plane.Arm.Collar.Entry (exterior_estimate ring_estimate mark_sample represented_of_realization)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {d : ℝ} {t : ℕ → ℝ}
    (r : Surface.Realization ρ β μ π g (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {F G P Q X : Set ℂ} {J K : MeasurableSpace (Field 2)}

include r hS hβ ht ha' hω in
theorem controls (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hP : Sweep.Window P) (hQ : Sweep.Window Q) (ho : IsOpen P)
    (hX : Sweep.Window X) (ho' : IsOpen X) (hFP : closure F ⊆ P)
    (hGQ : closure G ⊆ Q) (hPX : closure P ⊆ X) (hXQ : Disjoint X Q)
    (hface : Transports ρ β μ π g (fun i => seen (sites t ω P i)) J)
    (hring : Transports ρ β μ π g
      (fun i => seen ↑(sites t ω P i \ sites t ω F i)) K) (hd : 0 < d) :
    letI := instMeasurableSpaceField 2
    let A := sites t ω F
    let B := sites t ω G
    let U := sites t ω P
    let V := sites t ω Q
    FaceBound ρ β π g A B U V d ∧ RingBound β A B U V d := by
  let _ := instMeasurableSpaceField 2
  let η := min (d/12) 1
  have he : 0 < η := lt_min (by positivity) zero_lt_one
  have he' : η ≤ 1 := min_le_right _ _
  have hη : 12 * η ≤ d := by linarith only [show η ≤ d/12 from min_le_left _ _]
  have hf := sites_mono hP (subset_closure.trans hFP) t ω
  have hg := sites_mono hQ (subset_closure.trans hGQ) t ω
  have hdis := sites_disjoint hP hQ (hXQ.mono_left (subset_closure.trans hPX)) t ω
  constructor
  · obtain ⟨D,E,b,c,j,k,hb,hc,h⟩ :=
      exterior_estimate hS hβ he he' ht ha' ω hω hF hP ho hFP hf
    exact face_control r.mesh r.field hface (represented_of_realization r hS hβ J)
      ((measurable_read b j).prodMk (measurable_read c k))
      (fun i => (Opening.Block.Distance.measurable hS z a b j i).prodMk
        (Opening.Block.Distance.measurable hS z a c k i)) (mark_sample r hb hc j k)
      (.of_forall fun i => ⟨hf i,hg i,hdis i⟩) he hη h
  obtain ⟨D,E,b,c,j,k,hb,hc,h⟩ :=
    ring_estimate hS hβ he he' ht ha' ω hω hP hQ hF hG hX ho' hPX hXQ hdis
  exact ring_control r.mesh r.field hring (represented_of_realization r hS hβ K)
    ((measurable_read b j).prodMk (measurable_read c k))
    (fun i => (Opening.Block.Distance.measurable hS z a b j i).prodMk
      (Opening.Block.Distance.measurable hS z a c k i)) (mark_sample r hb hc j k) he hη h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
