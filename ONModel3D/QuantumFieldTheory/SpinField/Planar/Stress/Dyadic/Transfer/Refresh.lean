module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Survey

/-! A change of variables on the Palm plan. It suffices to estimate a
single fresh choice of heights at each fixed geometry. The dimension
of the enlarged table can vary with the geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}

theorem gate_ae (b : Bool) : ∀ᵐ ω ∂(N.palmLaw b).toMeasure, ω ∈ N.gate b :=
  Measure.ae_smul_measure (ae_restrict_mem (μ := law.toMeasure) (N.measurable_gate b))
    (ENNReal.ofReal (N.intensity b))⁻¹

theorem wall_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (hr' : 0 < r) (he : Function.Even W.value) (p : Part) (b : Bool) :
    Integrable (fun ω => wallReading ν (total r (N.changes W ν p b ω)) r)
      (N.palmLaw b).toMeasure := by
  have h := N.planBound W hν hc p b hr (fun t => N.depth_le hc t b) he
  refine wallReading_integrable (preservesWall_state hν r) hr' ?_ ?_ ?_
  · simp only [total, Finset.sum_apply]
    exact Finset.measurable_fun_sum _ h.measurable
  · simp only [total, Finset.sum_apply]
    exact integrable_finsetSum _ fun u hu => (h.state u hu).integrable (by norm_num)
  intro ω σ τ ht
  simp only [total, Finset.sum_apply]
  exact Finset.sum_congr rfl fun u hu => h.support u hu ω ht

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {q : Sample × Ω → Sample} {B : ℝ}

private theorem refresh_le {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ}
    [IsProbabilityMeasure π] {g : Ξ × Ω → Ξ} {F : Ξ → ℝ}
    (hq : MeasurePreserving g (π.prod ρ) π) (hi : Integrable F π)
    (hb : ∀ᵐ ω ∂π, (∫ η, F (g (ω, η)) ∂ρ) ≤ B) : (∫ ω, F ω ∂π) ≤ B := by
  have hm := hq.integrable_comp_of_integrable hi
  have hmap := integral_map hq.aemeasurable (f := F) (by
    rw [hq.map_eq]
    exact hi.aestronglyMeasurable)
  rw [hq.map_eq] at hmap
  refine hmap.trans_le ?_
  change Integrable (fun z => F (g z)) (π.prod ρ) at hm
  rw [integral_prod _ hm]
  refine (integral_mono_ae hm.integral_prod_left (integrable_const B) ?_).trans_eq ?_
  · exact hb
  rw [integral_const, probReal_univ, one_smul]

/-- A measure preserving refresh leaves the Palm average of the signed
wall bound unchanged. A position witnessing the gate may be chosen
after the outer integral has been disintegrated. -/
theorem wall_average (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (hr' : 0 < r) (he : Function.Even W.value) (p : Part) (b : Bool)
    (hq : MeasurePreserving q ((N.palmLaw b).toMeasure.prod ρ) (N.palmLaw b).toMeasure)
    (hb : ∀ ω i, N.anchor ω (b,i) = 0 →
      (∫ η, wallReading ν (total r (N.changes W ν p b (q (ω,η)))) r ∂ρ) ≤ B) :
    (∫ ω, wallReading ν (total r (N.changes W ν p b ω)) r ∂(N.palmLaw b).toMeasure) ≤ B := by
  let F := fun ω => wallReading ν (total r (N.changes W ν p b ω)) r
  have hi : Integrable F (N.palmLaw b).toMeasure := N.wall_integrable W hν hc hr hr' he p b
  refine refresh_le hq hi ?_
  filter_upwards [N.gate_ae b] with ω hω
  obtain ⟨i, hi'⟩ := hω
  exact hb ω i hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
