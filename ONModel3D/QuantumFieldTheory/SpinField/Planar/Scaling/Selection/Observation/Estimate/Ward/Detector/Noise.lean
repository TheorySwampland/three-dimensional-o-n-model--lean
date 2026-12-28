module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Detector.Pair

/-! # The Gaussian contraction against any number of distinct reports -/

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

open StatisticalMechanics.FixedCenter.Large.Window (integral_sq_normal)

theorem product_window {F : Fin n → Ω → ℝ} (hF : ∀ i, Window ν (F i)) (s : Finset (Fin n)) :
    Window ν (fun ω => ∏ i ∈ s, F i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Window.const ν 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i).mul ih

private theorem normal_pickup (a : ℝ) :
    (∫ x : ℝ, x * (a + x) ∂gaussianReal 0 1) = 1 := by
  have h : ∀ d : ℕ, Integrable (fun t : ℝ => t ^ d) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x => x)
      (by simp [integrableExpSet_fun_id_gaussianReal])
  have h₁ : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by simpa using h 1
  simp only [mul_add,← sq]
  rw [integral_add (h₁.mul_const a) (h 2),integral_mul_const,integral_id_gaussianReal,
    integral_sq_normal,zero_mul,zero_add]

private theorem normal_add (a : ℝ) :
    (∫ x : ℝ, a + x ∂gaussianReal 0 1) = a := by
  have h : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using (integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
      (μ := gaussianReal 0 1) (by simp [integrableExpSet_fun_id_gaussianReal]) 1)
  rw [integral_add (integrable_const a) h,integral_id_gaussianReal]
  simp

theorem contraction (e : Fin n ↪ I × Fin 2) (d : I × Fin 2) (a : Fin n → ℝ) :
    (∫ ξ : Noise, ξ d * ∏ k, (a k + ξ (e k)) ∂Grid.noise I) =
      ∑ k, if d = e k then ∏ l ∈ Finset.univ.erase k, a l else 0 := by
  let f (u : I × Fin 2) (x : ℝ) :=
    (if u = d then x else 1) * ∏ k, if u = e k then a k + x else 1
  have he (ξ : Noise) : ∏ u, f u (ξ u) = ξ d * ∏ k, (a k + ξ (e k)) := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    rw [Finset.prod_comm]
    simp
  simp only [← he]
  rw [Grid.noise,integral_fintype_prod_eq_prod]
  have hf (k : Fin n) (x : ℝ) :
      f (e k) x = (if e k = d then x else 1) * (a k + x) := by
    simp [f]
  by_cases h : ∃ k, d = e k
  case neg =>
    push Not at h
    have hz (x : ℝ) : f d x = x := by simp [f,h]
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hz])]
    simp [h]
  obtain ⟨k,rfl⟩ := h
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun j _ hj =>
    ite_eq_right (e.injective.ne (Ne.symm hj))),ite_eq_left rfl]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)),Finset.prod_map]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have hp : (∫ x, f (e k) x ∂gaussianReal 0 1) = 1 := by
      simp only [hf,ite_true]
      exact normal_pickup _
    rw [hp,one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hn := e.injective.ne (Finset.mem_erase.mp hj).1
    simp only [hf,ite_eq_right hn,one_mul]
    exact normal_add _
  intro u _ hu
  have hne (j : Fin n) : u ≠ e j := fun h => hu (Finset.mem_map.mpr
    ⟨j,Finset.mem_univ _,h.symm⟩)
  simp [f,hne]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
