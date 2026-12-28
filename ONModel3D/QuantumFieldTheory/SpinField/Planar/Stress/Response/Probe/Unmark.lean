module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Noise

/-! Removal of both extra report noises from any integrable pairing
whose ordinary factor is unchanged by the two marked reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Chain.Detector (joint)


variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {U : Grid.Table (I ⊕ Fin 2)} {a : ℝ} {F : Sample (I ⊕ Fin 2) → ℝ}

def pure (U : Grid.Table (I ⊕ Fin 2)) (σ : SpinConfiguration 2) : ℝ :=
  U.signal (leftLabel I) σ * U.signal (rightLabel I) σ

theorem unmark (hF : Integrable (fun p => F p * (product U p - a))
    (joint ν (I ⊕ Fin 2)).toMeasure)
    (hl : ∀ p, F (flip (leftLabel I) p) = F p)
    (hr : ∀ p, F (flip (rightLabel I) p) = F p) :
    Integrable (fun p => F p * (pure U p.1 - a)) (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, F p * (product U p - a) ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
      (∫ p, F p * (pure U p.1 - a) ∂(joint ν (I ⊕ Fin 2)).toMeasure) := by
  let G (p : Sample (I ⊕ Fin 2)) := F p *
    (U.signal (leftLabel I) p.1 * output U.signal p (rightLabel I) - a)
  have hne : rightLabel I ≠ leftLabel I := by
    intro he
    have hh := congrArg Prod.fst he
    exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj hh)
  obtain ⟨hi, he⟩ := reflect_average (leftLabel I) hF (G := G) (by
    intro p
    simp only [G, hl, flip_fst, product, output, flip_self, flip_other _ hne]
    ring)
  obtain ⟨hj, hf⟩ := reflect_average (rightLabel I) hi
    (G := fun p => F p * (pure U p.1 - a)) (by
      intro p
      simp only [G, hr, flip_fst, pure, output, flip_self]
      ring)
  exact ⟨hj, he.trans hf⟩

theorem window_two {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {Z : Ω → ℝ} (hZ : Posterior.Window μ Z) : MemLp Z 2 μ.toMeasure := by
  apply (memLp_two_iff_integrable_sq hZ.measurable.aestronglyMeasurable).mpr
  simpa only [sq_abs] using hZ.moment 2

theorem product_two (hu : FiniteMoment ν U) (a : ℝ) :
    MemLp (fun p => product U p - a) 2 (joint ν (I ⊕ Fin 2)).toMeasure :=
  (window_two ((Chain.Detector.lift_output hu.signal (leftLabel I)).mul
    (Chain.Detector.lift_output hu.signal (rightLabel I)))).sub (memLp_const _)

theorem unmark_restrict (hu : FiniteMoment ν U) (a : ℝ) (e : J ↪ I ⊕ Fin 2)
    (he : ∀ i j, e i ≠ .inr j) {Z : Sample J → ℝ} (hZ : MemLp Z 2 (joint ν J).toMeasure) :
    let G := fun p => Z (Mesh.Root.Trim.restrict e p) * (product U p - a)
    Integrable G (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, G p ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
        ∫ p, Z p * (pure U p.1 - a) ∂(joint ν J).toMeasure := by
  intro G
  have hp : MeasurePreserving (Mesh.Root.Trim.restrict e) (joint ν (I ⊕ Fin 2)).toMeasure
      (joint ν J).toMeasure := Mesh.Root.Trim.preserving_restrict ν e
  have hg : Integrable G (joint ν (I ⊕ Fin 2)).toMeasure :=
    (hZ.comp_measurePreserving hp).integrable_mul (product_two hu a)
  have hr (j : Fin 2) (p) : Z (Mesh.Root.Trim.restrict e (flip (.inr j,0) p)) =
      Z (Mesh.Root.Trim.restrict e p) :=
    congrArg Z (restrict_flip e j (fun i => he i j) p)
  refine ⟨hg, (unmark (F := Z ∘ Mesh.Root.Trim.restrict e) (U := U) (a := a) hg
    (hr 0) (hr 1)).2.trans ?_⟩
  have hm : Measurable (fun p : Sample J => pure U p.1 - a) :=
    (((hu.signal _).measurable.mul (hu.signal _).measurable).comp measurable_fst).sub
      measurable_const
  have hf : AEStronglyMeasurable (fun p => Z p * (pure U p.1 - a))
      (joint ν J).toMeasure := hZ.aestronglyMeasurable.mul hm.aestronglyMeasurable
  rw [← hp.map_eq] at hf
  have hh := integral_map hp.aemeasurable hf
  rw [hp.map_eq] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
