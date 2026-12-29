module

public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

theorem measurableSet_ae_measure (ν : Measure B) [SFinite ν] {s : Set (A × B)}
    (hs : MeasurableSet s) : MeasurableSet {x : A | ∀ᵐ y ∂ν, (x, y) ∈ s} := by
  simp_rw [ae_iff]
  refine measurableSet_eq_fun ?_ measurable_const
  simpa only [Kernel.const_apply, preimage, mem_compl_iff] using
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const A ν) hs.compl

/-- A measurable section of the second kernel can be chosen with one uniform seed
for the whole joint law of the base and the first coordinate. -/
theorem exists_anchor [StandardBorelSpace B] [Nonempty B]
    (μ : Measure C) [SFinite μ] (P : Kernel C A) (Q : Kernel C B)
    [IsMarkovKernel P] [IsMarkovKernel Q] {s : Set (C × A × B)}
    (hs : MeasurableSet s) (h : ∀ᵐ c ∂μ, ∀ᵐ a ∂P c, ∀ᵐ b ∂Q c, (c, a, b) ∈ s) :
    ∃ anchor : C → B, Measurable anchor ∧ ∀ᵐ c ∂μ, ∀ᵐ a ∂P c, (c, a, anchor c) ∈ s := by
  obtain ⟨draw, hdraw, hmap⟩ := Q.exists_measurable_map_eq_unitInterval
  let R : Set ((C × A) × I) := {x | (x.1.1, x.1.2, draw x.1.1 x.2) ∈ s}
  have hR : MeasurableSet R :=
    hs.preimage (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (hdraw.comp (measurable_fst.fst.prodMk measurable_snd))))
  have hprod : ∀ᵐ x ∂(μ ⊗ₘ P), ∀ᵐ t ∂(volume : Measure I), (x, t) ∈ R := by
    apply (Measure.ae_compProd_iff (measurableSet_ae_measure volume hR)).2
    filter_upwards [h] with c hc
    filter_upwards [hc] with a ha
    have hsection : MeasurableSet {b | (c, a, b) ∈ s} :=
      hs.preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← hmap c] at ha
    exact (ae_map_iff hdraw.of_uncurry_left.aemeasurable hsection).1 ha
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm hR).1 hprod).exists
  exact ⟨fun c => draw c t, hdraw.of_uncurry_right, Measure.ae_ae_of_ae_compProd ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
