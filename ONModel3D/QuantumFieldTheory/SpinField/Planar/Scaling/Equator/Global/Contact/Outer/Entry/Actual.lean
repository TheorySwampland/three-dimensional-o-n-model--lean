module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Ramp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Collar

/-! Uniform one-sided bounds from screened reports on the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Critical StatisticalMechanics UniqueCFT.Entropy
open Plane.Bridge (Config)
open Recovery.Plane (Realization Transports)
open Recovery.Cell (measurable_read)
open Recovery.Strong.Mesh (field)
open Reveal (seen)
open NonGaussian (betaChi)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {d : ℝ} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (ha' : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {F G P Q X : Set ℂ} {J K : MeasurableSpace (Field 2)}

include r hν hS ha hlim hμ ht ha' hω in
theorem controls (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hP : Sweep.Window P) (hQ : Sweep.Window Q) (ho : IsOpen P)
    (hX : Sweep.Window X) (ho' : IsOpen X) (hFP : closure F ⊆ P)
    (hGQ : closure G ⊆ Q) (hPX : closure P ⊆ X) (hXQ : Disjoint X Q)
    (hface : Transports ρ ν.toMeasure μ π g (fun i => seen (sites t ω P i)) J)
    (hring : Transports ρ ν.toMeasure μ π g
      (fun i => seen ↑(sites t ω P i \ sites t ω F i)) K) (hd : 0 < d) :
    letI := instMeasurableSpaceField 2
    let A := sites t ω F
    let B := sites t ω G
    let U := sites t ω P
    let V := sites t ω Q
    FaceBound ρ ν π g A B U V d ∧ RingBound ν A B U V d := by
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
      exterior_estimate hν hS ha hlim hμ he he' ht ha' ω hω hF hP ho hFP hf
    exact face_control hν r.mesh r.field hface (represented_of_realization hS hlim r J)
      ((measurable_read b j).prodMk (measurable_read c k))
      (fun i => (Recovery.Block.Distance.measurable hS z a b j i).prodMk
        (Recovery.Block.Distance.measurable hS z a c k i)) (mark_sample r hb hc j k)
      (.of_forall fun i => ⟨hf i,hg i,hdis i⟩) he hη h
  obtain ⟨D,E,b,c,j,k,hb,hc,h⟩ :=
    ring_estimate hν hS ha hlim hμ he he' ht ha' ω hω hP hQ hF hG hX ho' hPX hXQ hdis
  exact ring_control r.mesh r.field hring (represented_of_realization hS hlim r K)
    ((measurable_read b j).prodMk (measurable_read c k))
    (fun i => (Recovery.Block.Distance.measurable hS z a b j i).prodMk
      (Recovery.Block.Distance.measurable hS z a c k i)) (mark_sample r hb hc j k) he hη h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
