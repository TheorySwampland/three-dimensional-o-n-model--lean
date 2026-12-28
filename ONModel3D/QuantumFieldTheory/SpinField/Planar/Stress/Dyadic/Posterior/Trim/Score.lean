module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Conditional

/-! The conditional score under the law generating the reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

open Critical NonGaussian StatisticalMechanics

omit [Fintype I] in
theorem measurable_raw_test (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : I) (b : Axis) : Measurable (fun p : Ω × Noise => score S V p.2 i b p.1) :=
  (measurable_score_with (S := fun _ => S) (V := fun _ => V) (y := id)
    (fun k => (hS k).comp measurable_snd) (fun k a j => (hV k a j).comp measurable_snd)
    measurable_pi_apply i b).comp measurable_swap

theorem sample_eq_clipMean (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : I) (b : Axis) {r : ℝ} (hr : 0 ≤ r) (p : Ω × Noise) :
    sample ν S (Trim.clip r ∘ fun q : Ω × Noise => score S V q.2 i b q.1) p =
      clipMean (scoreLaw ν S V i b) r p := by
  unfold clipMean scoreLaw image sample
  rw [integral_map (measurable_score hS hV _ _ _).aemeasurable
    (clip_test hr).1.aestronglyMeasurable, posterior_eq_integral ν hS]
  rfl

theorem sampledScore_measurable (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (i : I) (b : Axis) : Measurable (sampledScore ν S V i b) := by
  have hy (u) : Measurable fun p => output S p u :=
    (measurable_pi_apply u).comp (measurable_output hS)
  exact measurable_posterior_with ν (S := fun _ => S) (y := output S)
    (X := fun p => score S V (output S p) i b) (fun u => (hS u).comp measurable_snd) hy
    (measurable_score_with (S := fun _ => S) (V := fun _ => V)
      (fun u => (hS u).comp measurable_snd)
      (fun k a j => (hV k a j).comp measurable_snd) hy i b)

theorem sampledScore_control (hS : ∀ u, Measurable (S u))
    (hV : ∀ k a j, Measurable (V k a j))
    (hi : ∀ j, Integrable (fun ω => V i b j ω ^ 2) ν.toMeasure)
    (hs : ∀ y, Integrable (score S V y i b) ν.toMeasure) :
    ClipControl (ν.toMeasure.prod (Mesh.Grid.noise I)) (sampledScore ν S V i b)
      (scoreLaw ν S V i b) (∑ j, ∫ ω, V i b j ω ^ 2 ∂ν.toMeasure) := by
  refine ⟨sampledScore_measurable ν hS hV i b,
    measurable_scoreLaw (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
      (fun _ => rfl) hS hV i b (q := id) measurable_id,
    scoreLaw_probability ν hS hV i b, ?_⟩
  intro r hr
  obtain ⟨h₂, he⟩ := integral_rawScore_sq S hi (hV i b)
  have h := sample_clip_mean (ν := ν) hS (measurable_raw_test hS hV i b) hs h₂ hr
  simp only [sample_eq_clipMean ν hS hV i b hr.le] at h
  rw [← he]
  exact h

variable {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}

omit [Fintype I] in
theorem score_integrable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (y : Noise) : Integrable (score S V y i b) ν.toMeasure := by
  unfold score
  refine integrable_finsetSum _ fun j _ => ?_
  obtain ⟨C, hc⟩ := (hV i b j).2
  exact ((integrable_const _).sub ((hS _).integrable ν)).mul_bdd
    (hV i b j).1.aestronglyMeasurable (c := C)
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hc ω)

theorem bounded_score_control (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) :
    ClipControl (ν.toMeasure.prod (Mesh.Grid.noise I)) (sampledScore ν S V i b)
      (scoreLaw ν S V i b) (∑ j, ∫ ω, V i b j ω ^ 2 ∂ν.toMeasure) :=
  sampledScore_control (fun u => (hS u).1) (fun k a j => (hV k a j).1)
    (fun j => by simp only [sq]; exact ((hV i b j).mul (hV i b j)).integrable ν)
    (score_integrable ν hS hV i b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
