module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Detector.Mark

/-!
# Posterior score of a marked pair

Bayes' identity transfers the posterior calculation to fresh independent
noise. Only the two marked positions contribute.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory Posterior
namespace Detector

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

open scoped Classical

def pickup (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Label → Fin 2 → Ω → ℝ) (i : I) (b : Label) (u v : I × Fin 2) : ℝ :=
  if i = u.1 then ∫ ω, V i b u.2 ω * S v ω ∂ν.toMeasure else 0

omit [Fintype I] in
theorem pickup_sum (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Label → Fin 2 → Ω → ℝ) (i : I) (b : Label) (u v : I × Fin 2) :
    (∑ j : Fin 2, if (i, j) = u then ∫ ω, V i b j ω * S v ω ∂ν.toMeasure else 0) =
      pickup ν S V i b u v := by
  rcases u with ⟨q, t⟩
  by_cases h : i = q <;> simp [pickup, h]

theorem raw_pair (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j))
    (i : I) (b : Label) (u v : I × Fin 2) :
    let F := fun p : Ω × Noise =>
      score S V (output S p) i b p.1 * (output S p u * output S p v)
    Integrable F (joint ν I).toMeasure ∧
    (∫ p, F p ∂(joint ν I).toMeasure) = pickup ν S V i b u v + pickup ν S V i b v u := by
  intro F
  let f (j : Fin 2) (p : Ω × Noise) := p.2 (i, j) * V i b j p.1 *
    (output S p u * output S p v)
  have he : F = fun p => ∑ j, f j p := by
    funext p
    simp only [F, f, score, output, add_sub_cancel_left, Finset.sum_mul]
  have hi (j : Fin 2) : Integrable (f j) (joint ν I).toMeasure :=
    (marked_term hS (hV i b j) (i,j) u v).1
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j), ← pickup_sum, ← pickup_sum ν S V i b v u,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (marked_term hS (hV i b j) (i,j) u v).2

theorem score_pair (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j))
    (i : I) (b : Label) (u v : I × Fin 2) :
    let F := fun p : Ω × Noise =>
      sampledScore ν S V i b p * (output S p u * output S p v)
    Integrable F (joint ν I).toMeasure ∧
    (∫ p, F p ∂(joint ν I).toMeasure) = pickup ν S V i b u v + pickup ν S V i b v u := by
  intro F
  let f := fun p : Ω × Noise => score S V p.2 i b p.1 * (p.2 u * p.2 v)
  have hf : Measurable f := by
    have hv := measurable_score_with (S := fun _ : Noise => S) (V := fun _ : Noise => V)
      (y := id) (fun t => (hS t).measurable.comp measurable_snd)
      (fun l a t => (hV l a t).measurable.comp measurable_snd) measurable_pi_apply i b
    exact (hv.comp measurable_swap).mul
      (((measurable_pi_apply u).comp measurable_snd).mul
        ((measurable_pi_apply v).comp measurable_snd))
  have he : Posterior.sample ν S f = F := by
    funext p
    change posterior ν S (output S p) (fun ω =>
      score S V (output S p) i b ω * (output S p u * output S p v)) =
      posterior ν S (output S p) (score S V (output S p) i b) * _
    unfold posterior
    simp only [mul_right_comm _ (output S p u * output S p v), integral_mul_const]
    ring
  obtain ⟨hi, hu⟩ := integral_sample (fun t => (hS t).measurable) hf (raw_pair hS hV i b u v).1
  rw [he] at hi hu
  exact ⟨hi, hu.trans (raw_pair hS hV i b u v).2⟩

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
