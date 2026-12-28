module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Noise

/-! # Extract one marked spin from the full product of reports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open ProbabilityTheory Construction Construction.Mesh
open Construction.Posterior (Window output sampledScore)
open Construction.Mesh.Chain (Label Jet)
open Construction.Mesh.Chain.Detector (joint lift_noise lift_output lift_left)
open scoped Classical

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {n : ℕ}
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ} {V : I → Chain.Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

theorem product_report (hS : ∀ t, Window ν (S t)) (e : Fin n ↪ I × Fin 2) :
    Window (joint ν I) (fun p => ∏ k, output S p (e k)) :=
  product_window (fun k => lift_output hS (e k)) _

omit [Fintype I] in
theorem product_rest (hS : ∀ t, Window ν (S t)) (e : Fin n ↪ I × Fin 2) (k : Fin n) :
    Window ν (fun ω => ∏ l ∈ Finset.univ.erase k, S (e l) ω) :=
  product_window (fun l => hS (e l)) _

theorem marked_term {W : Ω → ℝ} (hS : ∀ t, Window ν (S t)) (hW : Window ν W)
    (d : I × Fin 2) (e : Fin n ↪ I × Fin 2) :
    let f (p : Ω × Noise) := p.2 d * W p.1 * ∏ k, output S p (e k)
    Integrable f (joint ν I).toMeasure ∧
    (∫ p, f p ∂(joint ν I).toMeasure) =
      ∑ k, if d = e k then ∫ ω, W ω * ∏ l ∈ Finset.univ.erase k, S (e l) ω ∂ν.toMeasure
        else 0 := by
  intro f
  have hi : Integrable f (ν.toMeasure.prod (Grid.noise I)) :=
    (((lift_noise ν d).mul (lift_left hW)).mul (product_report hS e)).integrable
  refine ⟨hi,?_⟩
  let g (k : Fin n) (ω : Ω) :=
    if d = e k then W ω * ∏ l ∈ Finset.univ.erase k, S (e l) ω else 0
  have hg (k) : Integrable (g k) ν.toMeasure := by
    by_cases h : d = e k
    · simp only [g,h,ite_true]
      exact (hW.mul (product_rest hS e k)).integrable
    simp only [g,ite_eq_right h]
    exact integrable_const 0
  have he (ω : Ω) : (∫ ξ, f (ω,ξ) ∂Grid.noise I) = ∑ k, g k ω := by
    have hx (ξ : Noise) : f (ω,ξ) =
        W ω * (ξ d * ∏ k, (S (e k) ω + ξ (e k))) := by
      simp only [f,output]
      ring
    simp only [hx]
    rw [integral_const_mul,contraction e d (fun k => S (e k) ω),Finset.mul_sum]
    simp only [g,mul_ite,mul_zero]
  change (∫ p, f p ∂ν.toMeasure.prod (Grid.noise I)) = _
  rw [integral_prod f hi]
  simp only [he]
  rw [integral_finsetSum Finset.univ (fun k _ => hg k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : d = e k <;> simp [g,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
