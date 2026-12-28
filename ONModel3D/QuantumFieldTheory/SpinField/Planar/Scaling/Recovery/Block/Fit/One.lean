module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Noisy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Physical

/-! Magnetic prediction on either side of any convergent rectangle.
The cuts may generate a prescribed open strip on the observed side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical NonGaussian Filter QFTInfra.Foundation MeasureTheory Scaling
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2} {b : ℕ → Cut}
    {e : ℕ → Site × Site} {u v : Point 2} {D : Set (Point 2)} {δ : ℝ}
    {B : ℕ → Set Site} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hD : IsOpen D) (hb : Generates D μ b)
    (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ)

include hν hS ha h hμ hD hb hw hu hv hδ

theorem inner (ht : Placement.thin u v δ ⊆ D)
    (hs : D ⊆ Placement.inside u v)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site), ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    One (fun i => (rect (e i) : Set Site)) B ν S z a b := by
  have hc : Contains D a (fun i => (rect (e i) : Set Site)) :=
    fun f hf => Placement.inner hu hv f ⟨hf.1,hf.2.trans hs⟩
  exact of_noisy hν hS hD hc hb ha h hμ (Fit.noisy_inner hν ha hw hu hv hδ ht hg)

theorem outer (ht : Placement.border u v δ ⊆ D)
    (hs : D ⊆ Placement.outside u v)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site)ᶜ, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    One (fun i => (rect (e i) : Set Site)ᶜ) B ν S z a b := by
  have hc : Contains D a (fun i => (rect (e i) : Set Site)ᶜ) :=
    fun f hf => Placement.outer hu hv f ⟨hf.1,hf.2.trans hs⟩
  exact of_noisy hν hS hD hc hb ha h hμ (Fit.noisy_outer hν ha hw hu hv hδ ht hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
