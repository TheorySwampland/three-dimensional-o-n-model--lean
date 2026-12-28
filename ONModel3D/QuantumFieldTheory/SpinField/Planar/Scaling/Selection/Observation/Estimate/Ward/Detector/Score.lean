module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Mark

/-! # Bayes identity for a score and a product of reports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Construction Construction.Mesh
open Construction.Posterior (Window output sampledScore)
open Construction.Mesh.Chain (Label Jet)
open Construction.Mesh.Chain.Detector (joint lift_noise lift_output lift_left)
open scoped Classical

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {n : ℕ}
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ} {V : I → Chain.Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

open Construction.Posterior (score posterior integral_sample measurable_score_with)

def pickup (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Chain.Label → Fin 2 → Ω → ℝ) (i : I) (b : Chain.Label)
    (e : Fin n ↪ I × Fin 2) (k : Fin n) : ℝ :=
  if i = (e k).1 then
    ∫ ω, V i b (e k).2 ω * ∏ l ∈ Finset.univ.erase k, S (e l) ω ∂ν.toMeasure
  else 0

omit [Fintype I] in
theorem pickup_axis (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Chain.Label → Fin 2 → Ω → ℝ) (i : I) (b : Chain.Label)
    (e : Fin n ↪ I × Fin 2) (k : Fin n) :
    (∑ j : Fin 2, if (i,j) = e k then
      ∫ ω, V i b j ω * ∏ l ∈ Finset.univ.erase k, S (e l) ω ∂ν.toMeasure
      else 0) = pickup ν S V i b e k := by
  rw [pickup]
  by_cases he : i = (e k).1
  · rw [ite_eq_left he, Finset.sum_eq_single_of_mem (e k).2 (Finset.mem_univ _)]
    · rw [he,Prod.mk.eta,ite_eq_left rfl]
    exact fun j _ hj => ite_eq_right (fun h => hj (congrArg Prod.snd h))
  rw [ite_eq_right he]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => he (congrArg Prod.fst h))

theorem raw_score (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j))
    (i : I) (b : Chain.Label) (e : Fin n ↪ I × Fin 2) :
    let F (p : Ω × Noise) :=
      score S V (output S p) i b p.1 * ∏ k, output S p (e k)
    Integrable F (joint ν I).toMeasure ∧
    (∫ p, F p ∂(joint ν I).toMeasure) = ∑ k, pickup ν S V i b e k := by
  intro F
  let g (j : Fin 2) (p : Ω × Noise) := p.2 (i,j) * V i b j p.1 * ∏ k, output S p (e k)
  have he : F = fun p => ∑ j, g j p := by
    funext p
    simp only [F,g,score,output,add_sub_cancel_left,Finset.sum_mul]
  have hg (j) : Integrable (g j) (joint ν I).toMeasure :=
    (marked_term hS (hV i b j) (i,j) e).1
  rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => hg j,?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j)]
  simp_rw [← pickup_axis ν S V i b e]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  exact Finset.sum_congr rfl fun j _ => (marked_term hS (hV i b j) (i,j) e).2

theorem sampled_score (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j))
    (i : I) (b : Chain.Label) (e : Fin n ↪ I × Fin 2) :
    let F (p : Ω × Noise) := sampledScore ν S V i b p * ∏ k, output S p (e k)
    Integrable F (joint ν I).toMeasure ∧
    (∫ p, F p ∂(joint ν I).toMeasure) = ∑ k, pickup ν S V i b e k := by
  intro F
  let f (p : Ω × Noise) := score S V p.2 i b p.1 * ∏ k, p.2 (e k)
  have hf : Measurable f := by
    have hv := measurable_score_with (S := fun _ : Noise => S) (V := fun _ : Noise => V)
      (y := id) (fun t => (hS t).measurable.comp measurable_snd)
      (fun l a t => (hV l a t).measurable.comp measurable_snd) measurable_pi_apply i b
    exact (hv.comp measurable_swap).mul
      (Finset.univ.measurable_prod fun k _ => (measurable_pi_apply (e k)).comp measurable_snd)
  have he : Posterior.sample ν S f = F := by
    funext p
    change posterior ν S (output S p) (fun ω =>
      score S V (output S p) i b ω * ∏ k, output S p (e k)) =
      posterior ν S (output S p) (score S V (output S p) i b) * _
    unfold posterior
    simp only [mul_right_comm _ (∏ k, output S p (e k)), integral_mul_const]
    ring
  obtain ⟨hi,hu⟩ := integral_sample (fun t => (hS t).measurable) hf (raw_score hS hV i b e).1
  rw [he] at hi hu
  exact ⟨hi,hu.trans (raw_score hS hV i b e).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
