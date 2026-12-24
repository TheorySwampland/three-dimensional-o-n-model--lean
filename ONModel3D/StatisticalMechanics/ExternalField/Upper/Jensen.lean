module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Insertion
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Jensen's inequality for a product of small insertions. A bound on
the mean product with a surface cost controls the sum of the means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {G : ι → X → ℝ} {b s B K : ℝ}

theorem prod_one_add_le (ν : Measure X) [IsProbabilityMeasure ν] (J : Finset ι)
    (hG : ∀ i, Continuous (G i)) (hs : 0 ≤ s)
    (h : ∀ T ⊆ J, (∫ x, ∏ i ∈ T, G i x ∂ν) ≤ b ^ T.card) :
    (∫ x, ∏ i ∈ J, (1 + s * G i x) ∂ν) ≤ (1 + s * b) ^ J.card := by
  have hh := PhaseDiagram.Infrared.integral_prod_one_add_le ν (I := ↥J)
    (fun i x => G i.val x) (fun i => hG i.val) (b := b) (t := s) (fun T => ?_) hs
  · rw [Fintype.card_coe] at hh
    refine le_trans (le_of_eq ?_) hh
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (Finset.prod_coe_sort J fun i => 1 + s * G i x).symm)
  · have ht := h (T.map (Function.Embedding.subtype _)) (fun i hi => by
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact j.property)
    simpa only [Finset.prod_map,Finset.card_map,Function.Embedding.subtype_apply] using ht

theorem sub_sq_le_log {u : ℝ} (hu : 0 ≤ u) : u - u^2 ≤ Real.log (1 + u) := by
  have hp : 0 < 1 + u := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [← sub_nonneg]
  have he : 1 - (1+u)⁻¹ - (u - u^2) = u^3 / (1+u) := by
    field_simp
    ring
  rw [he]
  positivity

theorem sum_mean_le (ν : Measure X) [IsProbabilityMeasure ν] (J : Finset ι)
    (hG : ∀ i, Continuous (G i)) (hG0 : ∀ i x, 0 ≤ G i x) (hGB : ∀ i x, G i x ≤ B)
    (hs : 0 < s) (hb : 0 ≤ b)
    (h : (∫ x, ∏ i ∈ J, (1 + s * G i x) ∂ν) ≤ Real.exp K * (1 + s * b) ^ J.card) :
    (∑ i ∈ J, ∫ x, G i x ∂ν) ≤ K / s + J.card * (b + s * B^2) := by
  have hp (i x) : 0 < 1 + s * G i x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.le (hG0 i x))
  have hI {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc (i) : Continuous fun x => Real.log (1 + s * G i x) :=
    (continuous_const.add (continuous_const.mul (hG i))).log fun x => (hp i x).ne'
  have hS : Continuous fun x => ∑ i ∈ J, Real.log (1 + s * G i x) :=
    continuous_finsetSum _ fun i _ => hc i
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := ν) (f := fun x => ∑ i ∈ J, Real.log (1 + s * G i x))
    (Eventually.of_forall fun _ => Set.mem_univ _) (hI hS) (hI hS.rexp)
  simp only [Real.exp_sum,Real.exp_log (hp _ _)] at hj
  have hu : (1 + s * b) ^ J.card ≤ Real.exp (J.card * (s * b)) := by
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [Real.add_one_le_exp (s * b)]
  have hl := (hj.trans h).trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos K).le)
  rw [← Real.exp_add,Real.exp_le_exp,integral_finsetSum _ (fun i _ => hI (hc i))] at hl
  have hi (i : ι) : s * (∫ x, G i x ∂ν) - s^2 * B^2 ≤ ∫ x, Real.log (1 + s * G i x) ∂ν := by
    have he : (∫ x, s * G i x - s^2 * B^2 ∂ν) = s * (∫ x, G i x ∂ν) - s^2 * B^2 := by
      rw [integral_sub ((hI (hG i)).const_mul s) (integrable_const _),integral_const_mul]
      simp
    rw [← he]
    refine integral_mono (((hI (hG i)).const_mul s).sub (integrable_const _)) (hI (hc i))
      fun x => ?_
    refine le_trans ?_ (sub_sq_le_log (mul_nonneg hs.le (hG0 i x)))
    change s * G i x - s^2 * B^2 ≤ _
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 i x) (hGB i x) 2) (sq_nonneg s)
    linarith
  have hsum := (Finset.sum_le_sum fun i (_ : i ∈ J) => hi i).trans hl
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
  refine le_of_mul_le_mul_left ?_ hs
  have he : s * (K / s + J.card * (b + s * B^2)) = K + J.card * (s * b) + J.card * (s^2 * B^2) := by
    field_simp
    ring
  rw [he]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Upper
end
