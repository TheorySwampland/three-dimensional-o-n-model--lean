module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Decay

/-!
# Localization and positive powers for the radial approximation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

theorem integral_cut_cons {E : Set (Config 2 (n+1))} (hE : MeasurableSet E)
    (F : Config 2 (n+1) → ℝ) :
    (∫ q in {q : Point 2 × Config 2 n | Fin.cons q.1 q.2 ∈ E}, F (Fin.cons q.1 q.2)) =
      ∫ Y in E, F Y := by
  classical
  have hc : Measurable (fun q : Point 2 × Config 2 n => (Fin.cons q.1 q.2 : Config 2 (n+1))) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp measurable_snd
  have hm : MeasurableSet {q : Point 2 × Config 2 n | Fin.cons q.1 q.2 ∈ E} :=
    hE.preimage hc
  rw [← integral_indicator hm, ← integral_indicator hE, ← integral_cons]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [Set.indicator, Set.mem_ofPred_eq]

theorem cut_abs {E : Set (Config 2 (n+1))} (hE : MeasurableSet E)
    {F m : Config 2 (n+1) → ℝ} (hi : IntegrableOn F E) (hm : Continuous m)
    (hb : ∀ Y, |m Y| ≤ 1) (hs : ∀ Y, m Y ≠ 0 → Y ∈ E) :
    Integrable (fun Y => m Y * F Y) ∧ (∫ Y, |m Y * F Y|) ≤ ∫ Y in E, |F Y| := by
  classical
  have he : (fun Y => m Y * F Y) = (fun Y => m Y * E.indicator F Y) := by
    ext Y
    by_cases hy : Y ∈ E
    · rw [Set.indicator_of_mem hy]
    · rw [not_not.mp (mt (hs Y) hy), zero_mul, zero_mul]
  have hi' := (integrable_indicator_iff hE).mpr hi
  have hm' := hi'.bdd_mul hm.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun Y => by simpa only [Real.norm_eq_abs] using hb Y)
  have h := he.symm ▸ hm'
  refine ⟨h, ?_⟩
  rw [← integral_indicator hE]
  refine integral_mono h.abs ((integrable_indicator_iff hE).mpr hi.abs) fun Y => ?_
  by_cases hy : Y ∈ E
  · rw [Set.indicator_of_mem hy, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb Y)
  · rw [Set.indicator_of_notMem hy, not_not.mp (mt (hs Y) hy), zero_mul, abs_zero]

theorem sum_abs {F : Fin n → Config 2 (n+1) → ℝ} {V : ℝ}
    (hf : ∀ k, Integrable (F k) ∧ (∫ Y, |F k Y|) ≤ V) :
    Integrable (fun Y => ∑ k, F k Y) ∧
      (∫ Y, |∑ k, F k Y|) ≤ (n : ℝ) * V := by
  have hi := integrable_finsetSum Finset.univ (fun k _ => (hf k).1)
  have hg := integrable_finsetSum Finset.univ (fun k _ => (hf k).1.abs)
  refine ⟨hi,(integral_mono hi.abs hg (fun Y => Finset.abs_sum_le_sum_abs _ _)).trans ?_⟩
  rw [integral_finsetSum _ (fun k _ => (hf k).1.abs)]
  refine (Finset.sum_le_sum (fun k _ => (hf k).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem choose_power {γ : ℝ} (hΔ : 1/2 < Δ) (hΔ' : Δ < 3/4)
    (hγ : 3 < γ*(6 - 4*Δ)) (hγ' : γ ≤ 1) :
    3/4 < γ ∧ ∃ p : ℝ, 2*Δ < p ∧ p < 3 ∧ 0 < 2*Δ - 3 - p + γ*(6 - 2*p) := by
  have hn : 0 < γ := pos_of_mul_pos_left (by linarith : 0 < γ*(6 - 4*Δ)) (by linarith)
  have hl : 3/4 < γ := by nlinarith
  let e := γ*(6-4*Δ) - 3
  have he : 0 < e := sub_pos.mpr hγ
  have hu : e ≤ 1 := by unfold e; nlinarith
  refine ⟨hl,2*Δ + e/4,by linarith,by linarith,?_⟩
  have hx : γ*(6-4*Δ) - 3 = e := rfl
  nlinarith [mul_nonneg (sub_nonneg.mpr hγ') he.le]

/-- The full ball where two distinct labels are close to the center.
The cutoff radius may exceed the splitting scale by a power. -/
theorem double_mass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : 3 < γ*(6 - 4*Δ)) (hγ' : γ ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ t in (atBot : Filter Spacing),
      (∫ Y in {Y : Config 2 (n+1) | NearPair (d * t.val ^ γ) Y},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y)|) ≤
          C * t.val ^ η := by
  obtain ⟨_,p,hp,hp',he⟩ := choose_power h.lower h.upper hγ hγ'
  obtain ⟨C,hC,hb⟩ := split_near_power hν hS h hp hp' B hf hA hd hγ'
  refine ⟨C,_,hC,he,?_⟩
  filter_upwards [hb] with t ht
  rw [← integral_cut_cons (measurableSet_nearPair n _)]
  simpa only [Fin.cons_zero, Fin.tail_cons, Set.mem_ofPred_eq] using! ht.2

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
