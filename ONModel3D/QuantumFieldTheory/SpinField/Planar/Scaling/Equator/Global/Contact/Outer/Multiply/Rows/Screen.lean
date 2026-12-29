module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Actual

/-! Screened magnetic readings supply the finite-rank insertions
for any transported outer patch with a positive internal collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter UniqueCFT.Entropy
open scoped Topology

open MeasureTheory Critical StatisticalMechanics
open Equator.Plane.Bridge (Config)
open Recovery.Plane (Realization Transports)
open Recovery.Cell (measurable_read)
open Recovery.Strong.Mesh (field)
open Entry.Reveal (seen)
open NonGaussian (betaChi)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ω : ℕ → Circle × ℂ}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    {A P : Set ℂ}

theorem prepared (R : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    (hA : Sweep.Window A) (hP : Sweep.Window P) (ho : IsOpen P) (hAP : closure A ⊆ P)
    {J : MeasurableSpace (Field 2)}
    (hD : Transports ρ ν.toMeasure μ π g (fun i => seen (sites t ω P i)) J) :
    letI := instMeasurableSpaceField 2
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      Prepared ρ ν π g (sites_mono hP (subset_closure.trans hAP) t ω) η := by
  let _ := instMeasurableSpaceField 2
  intro η hη hη'
  have hf := sites_mono hP (subset_closure.trans hAP) t ω
  obtain ⟨D,E,b,c,j,k,hb,hc,h⟩ :=
    Entry.exterior_estimate hν hS ha hlim hμ hη hη' ht he ω hω hA hP ho hAP hf
  obtain ⟨N,L,F,hL,hF,hm,hs⟩ :=
    Entry.score R.mesh R.field hD (Entry.represented_of_realization hS hlim R J)
      ((measurable_read b j).prodMk (measurable_read c k))
      (fun i => (Recovery.Block.Distance.measurable hS z a b j i).prodMk
        (Recovery.Block.Distance.measurable hS z a c k i)) (Entry.mark_sample R hb hc j k) hη
  exact prepare hν R.mesh hf hη h hL hF hm hs

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
