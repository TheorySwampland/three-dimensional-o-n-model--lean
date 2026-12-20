module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Approximation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Inverse

/-! Joint linear domination on the torus, embedding/polynomial.md,
lines 83–88. The constant is independent of the torus size.
Adding two observables uses the convexity of the exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace PolynomialField

open StatMech.FrontierA Infrared

variable {N : ℕ+} {d k : ℕ} {β C D : ℝ} {Q R : Spin N → ℝ}

def Bound (β : ℝ) (Q : Spin N → ℝ) (C : ℝ) : Prop :=
  ∀ {k : ℕ} (g : DyadicTorus k → ℝ),
    (∫ η, Real.exp (∑ x, torusLaplace g x * Q (η x))
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤ Real.exp (C * isingTorusDirichlet g / 2)

def Dominated (β : ℝ) (Q : Spin N → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Bound β Q C

theorem dominated_monomial (hβ : 0 < β) (p : Fin d → Fin N) : Dominated β (monomial p) := by
  obtain ⟨C,hC,h⟩ := exists_partition_bound hβ p
  exact ⟨C,hC,fun g => integral_le_of_partition g (h g)⟩

theorem Bound.zero_mean (h : Bound β Q C) (f : DyadicTorus k → ℝ) (hf : ∑ x, f x = 0) :
    (∫ η, Real.exp (∑ x, f x * Q (η x)) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (C * frequencyCost f / 2) := by
  obtain ⟨g,hg,he⟩ := exists_potential f hf
  simpa only [hg,he] using h g

theorem Bound.mono (h : Bound β Q C) (hle : C ≤ D) : Bound β Q D := by
  intro k g
  have hn : 0 ≤ isingTorusDirichlet g :=
    (frequencyCost_torusLaplace g) ▸ frequencyCost_nonneg (torusLaplace g)
  exact (h g).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hn) (by norm_num)))

theorem Bound.smul (h : Bound β Q C) (a : ℝ) : Bound β (fun x => a * Q x) (C*a^2) := by
  intro k g
  have he (x) : torusLaplace (a • g) x = a * torusLaplace g x := by
    simp only [torusLaplace,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,mul_sub]
  have hv := h (a • g)
  simp only [he,isingTorusDirichlet_smul,mul_assoc] at hv
  simpa only [mul_assoc, mul_left_comm a] using hv

theorem Dominated.smul (h : Dominated β Q) (a : ℝ) : Dominated β (fun x => a * Q x) := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C*a^2,by positivity,hb.smul a⟩

private theorem integral_exp_add {I : Type} [Fintype I] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace (I → X)]
    (μ : Measure (I → X)) [IsFiniteMeasure μ] (f : I → ℝ)
    (P S : X → ℝ) (hP : Continuous P) (hS : Continuous S) {L : ℝ}
    (h₁ : (∫ η, Real.exp (∑ x, f x * (2 * P (η x))) ∂μ) ≤ L)
    (h₂ : (∫ η, Real.exp (∑ x, f x * (2 * S (η x))) ∂μ) ≤ L) :
    (∫ η, Real.exp (∑ x, f x * (P (η x) + S (η x))) ∂μ) ≤ L := by
  let F := fun (V : X → ℝ) (η : I → X) => Real.exp (∑ x, f x * V (η x))
  have hi (V : X → ℝ) (hV : Continuous V) : Integrable (F V) μ :=
    (continuous_finsetSum _ fun x _ =>
      (hV.comp (continuous_apply x)).const_mul (f x)).rexp.integrable_of_hasCompactSupport
        (.of_compactSpace _)
  let U := F (fun x => 2 * P x)
  let V := F (fun x => 2 * S x)
  have hu : Integrable U μ := hi _ (hP.const_mul 2)
  have hv : Integrable V μ := hi _ (hS.const_mul 2)
  have ht (η : I → X) :
      F (fun x => P x + S x) η ≤ (1/2) * U η + (1/2) * V η := by
    let A (H : X → ℝ) := ∑ x, f x * H (η x)
    have he : A (fun x => P x + S x) =
        (1/2 : ℝ) • A (fun x => 2*P x) + (1/2 : ℝ) • A (fun x => 2*S x) := by
      simp only [A,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    change Real.exp (A (fun x => P x + S x)) ≤ _
    rw [he]
    exact convexOn_exp.2 (Set.mem_univ (A (fun x => 2*P x))) (Set.mem_univ (A (fun x => 2*S x)))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hf : Integrable (fun η => (1/2) * U η + (1/2) * V η) μ :=
    (hu.const_mul (1/2)).add (hv.const_mul (1/2))
  refine (integral_mono (hi (fun x => P x + S x) (hP.add hS)) hf ht).trans ?_
  rw [integral_add (hu.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq (by ring)

theorem Dominated.add (h : Dominated β Q) (h' : Dominated β R)
    (hc : Continuous Q) (hc' : Continuous R) : Dominated β (fun x => Q x + R x) := by
  obtain ⟨C,hC,hb⟩ := h.smul 2
  obtain ⟨D,hD,hd⟩ := h'.smul 2
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro k g
  exact integral_exp_add (torusLaw N β (dyadicProjection k)).toMeasure (torusLaplace g)
    Q R hc hc' (hb.mono (le_add_of_nonneg_right hD) g) (hd.mono (le_add_of_nonneg_left hC) g)

end PolynomialField

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
