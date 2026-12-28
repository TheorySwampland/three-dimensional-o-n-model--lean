module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Detector.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean

/-! # Fresh noise in a score paired against two probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory ProbabilityTheory Posterior
namespace Detector

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

abbrev joint (ν : ProbabilityMeasure Ω) (I : Type) [Fintype I] :
    ProbabilityMeasure (Ω × (I × Fin 2 → ℝ)) :=
  ⟨ν.toMeasure.prod (Grid.noise I), inferInstance⟩

theorem lift_left {W : Ω → ℝ} (h : Window ν W) :
    Window (joint ν I) (fun p => W p.1) :=
  ⟨h.measurable.comp measurable_fst, fun n =>
    measurePreserving_fst.integrable_comp_of_integrable (h.moment n)⟩

theorem lift_noise (ν : ProbabilityMeasure Ω) (u : I × Fin 2) :
    Window (joint ν I) (fun p => p.2 u) :=
  ⟨(measurable_pi_apply _).comp measurable_snd, fun n =>
    measurePreserving_snd.integrable_comp_of_integrable ((noise_window u).moment n)⟩

theorem lift_output (hS : ∀ u, Window ν (S u)) (u : I × Fin 2) :
    Window (joint ν I) (fun p => output S p u) :=
  (lift_left (hS u)).add (lift_noise ν u)

open scoped Classical in
theorem marked_noise (d u v : I × Fin 2) (a b : ℝ) :
    (∫ ξ : Noise, ξ d * ((a + ξ u) * (b + ξ v)) ∂Grid.noise I) =
      (if d = u then b else 0) + (if d = v then a else 0) := by
  let μ := Grid.noise I
  have h₁ : Integrable (fun ξ : Noise => a*b * ξ d) μ :=
    (noise_window d).integrable.const_mul _
  have h₂ : Integrable (fun ξ : Noise => b * (ξ d * ξ u)) μ :=
    ((noise_window d).mul (noise_window u)).integrable.const_mul _
  have h₃ : Integrable (fun ξ : Noise => a * (ξ d * ξ v)) μ :=
    ((noise_window d).mul (noise_window v)).integrable.const_mul _
  have h₄ : Integrable (fun ξ : Noise => ξ d * ξ u * ξ v) μ :=
    (((noise_window d).mul (noise_window u)).mul (noise_window v)).integrable
  have he (ξ : Noise) : ξ d * ((a + ξ u) * (b + ξ v)) =
      a*b * ξ d + (b * (ξ d * ξ u) + (a * (ξ d * ξ v) + ξ d * ξ u * ξ v)) := by ring
  simp only [he]
  have h₅ : Integrable (fun ξ : Noise => a * (ξ d * ξ v) + ξ d * ξ u * ξ v) μ :=
    h₃.add h₄
  have h₆ : Integrable (fun ξ : Noise =>
      b * (ξ d * ξ u) + (a * (ξ d * ξ v) + ξ d * ξ u * ξ v)) μ := h₂.add h₅
  rw [integral_add h₁ h₆, integral_add h₂ h₅, integral_add h₃ h₄]
  simp only [μ, integral_const_mul, noise_mean, noise_pair, noise_odd, mul_zero, zero_add,
    add_zero, mul_ite, mul_one]

open scoped Classical in
theorem marked_term {W : Ω → ℝ} (hS : ∀ t, Window ν (S t)) (hW : Window ν W)
    (d u v : I × Fin 2) :
    let f (p : Ω × Noise) := p.2 d * W p.1 * (output S p u * output S p v)
    Integrable f (joint ν I).toMeasure ∧
    (∫ p, f p ∂(joint ν I).toMeasure) =
      (if d = u then ∫ ω, W ω * S v ω ∂ν.toMeasure else 0) +
      (if d = v then ∫ ω, W ω * S u ω ∂ν.toMeasure else 0) := by
  intro f
  have h₁ : Integrable f (ν.toMeasure.prod (Grid.noise I)) :=
    (((lift_noise ν d).mul (lift_left hW)).mul
      ((lift_output hS u).mul (lift_output hS v))).integrable
  refine ⟨h₁, ?_⟩
  have he (ω : Ω) : (∫ ξ, f (ω, ξ) ∂Grid.noise I) =
      (if d = u then W ω * S v ω else 0) + (if d = v then W ω * S u ω else 0) := by
    have eh (ξ : Noise) : f (ω, ξ) =
        W ω * (ξ d * ((S u ω + ξ u) * (S v ω + ξ v))) := by unfold f output; ring
    simp only [eh]
    rw [integral_const_mul, marked_noise, mul_add]
    simp only [mul_ite, mul_zero]
  change (∫ p, f p ∂ν.toMeasure.prod (Grid.noise I)) = _
  rw [integral_prod f h₁]
  simp only [he]
  split_ifs <;> try simp only [zero_add, add_zero, integral_zero]
  rw [integral_add (hW.mul (hS v)).integrable (hW.mul (hS u)).integrable]

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
