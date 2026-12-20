module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Approximation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A product of bounded local readings is a bounded pointwise limit
of products of exponential differences. Expanding the latter over the
subsets of the path uses only weights zero and the common step size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

variable {ι : Type*} {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {V : SpinConfiguration N → ℝ} {r s : ℕ} {β : ℝ}

private def expDifference (δ x : ℝ) : ℝ := (1 - Real.exp (-(δ*x))) / δ

private theorem tendsto_expDifference (x : ℝ) :
    Tendsto (fun δ => expDifference δ x) (𝓝[>] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t*x))) x 0 := by
    simpa only [Pi.neg_apply,zero_mul,neg_zero,Real.exp_zero,one_mul,neg_neg] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const x).neg.exp.const_sub 1)
  simpa only [expDifference,zero_add,zero_mul,neg_zero,Real.exp_zero,sub_self,sub_zero,
    smul_eq_mul,inv_mul_eq_div] using hd.tendsto_slope_zero_right

private theorem abs_expDifference_le {δ x : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hx : |x| ≤ 1) :
    |expDifference δ x| ≤ 2 := by
  have hm : |-(δ*x)| ≤ δ := by
    rw [abs_neg,abs_mul,abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hx
  rw [expDifference,abs_div,abs_of_pos hδ,div_le_iff₀ hδ,abs_sub_comm]
  exact (Real.abs_exp_sub_one_le (hm.trans hd)).trans (mul_le_mul_of_nonneg_left hm zero_le_two)

private theorem abs_prod_le (E : Finset ι) {f : ι → ℝ} {B : ℝ} (h : ∀ i ∈ E, |f i| ≤ B) :
    |∏ i ∈ E, f i| ≤ B^E.card := by
  rw [Finset.abs_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h

private theorem local_product (E : Finset ι) (C : ι → SpinConfiguration N → ℝ)
    (hC : ∀ i ∈ E, IsLocalL2 μ (Metric.closedBall 0 r) (C i))
    (hb : ∀ i ∈ E, ∀ σ, |C i σ| ≤ 1)
    (g : ℝ → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ x, |x| ≤ 1 → |g x| ≤ B) :
    IsLocalL2 μ (Metric.closedBall 0 r) (fun σ => ∏ i ∈ E, g (C i σ)) := by
  have hm : Measurable fun σ => ∏ i ∈ E, g (C i σ) :=
    Finset.measurable_prod _ fun i hi => hg.measurable.comp (hC i hi).measurable
  refine ⟨hm,MemLp.of_bound hm.aestronglyMeasurable (B^E.card) (ae_of_all _ fun σ => ?_),?_⟩
  · rw [Real.norm_eq_abs]
    exact abs_prod_le E fun i hi => hB _ (hb i hi σ)
  · intro σ τ hστ
    exact Finset.prod_congr rfl fun i hi => congrArg g ((hC i hi).dependsOn hστ)

private theorem zeroCross_expDifference (hr : IsReflectionPositiveState μ)
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (E : Finset ι) (C : ι → SpinConfiguration N → ℝ)
    (hC : ∀ i ∈ E, IsLocalL2 μ (Metric.closedBall 0 r) (C i))
    (hb : ∀ i ∈ E, ∀ σ, |C i σ| ≤ 1)
    (hz : ∀ d : ι → ℝ, (∀ i, d i ∈ Set.Icc 0 (β/2)) →
      ZeroCross μ (fun σ => Real.exp (-(∑ i ∈ E, d i * C i σ))) V)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ β/2) :
    ZeroCross μ (fun σ => ∏ i ∈ E, expDifference δ (C i σ)) V := by
  classical
  let W (t : Finset ι) (σ : SpinConfiguration N) := ∏ i ∈ t, Real.exp (-(δ * C i σ))
  have hw (t : Finset ι) (ht : t ⊆ E) : MemLp (W t) 2 μ := by
    refine (local_product t C (fun i hi => hC i (ht hi)) (fun i hi => hb i (ht hi))
      (fun x => Real.exp (-(δ*x))) (by fun_prop) (Real.exp δ) ?_).memLp
    intro x hx
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hx
  have hzero (t : Finset ι) (ht : t ⊆ E) : ZeroCross μ (W t) V := by
    let d (i : ι) := if i ∈ t then δ else 0
    have hd' (i : ι) : d i ∈ Set.Icc 0 (β/2) := by
      unfold d
      split
      · exact ⟨hδ.le,hd⟩
      · exact ⟨le_rfl,hδ.le.trans hd⟩
    have he : (fun σ => Real.exp (-(∑ i ∈ E, d i * C i σ))) = W t := by
      funext σ
      have hs : (∑ i ∈ E, d i * C i σ) = ∑ i ∈ t, δ * C i σ := by
        rw [← Finset.sum_subset ht (fun i _ hi => by simp [d,hi])]
        exact Finset.sum_congr rfl fun i hi => by rw [show d i = δ from ite_eq_left hi]
      rw [hs,← Finset.sum_neg_distrib,Real.exp_sum]
    exact he ▸ hz d hd'
  let F (t : Finset ι) := ((-1 : ℝ)^t.card / δ^E.card) • W t
  have he : (fun σ => ∏ i ∈ E, expDifference δ (C i σ)) = ∑ t ∈ E.powerset, F t := by
    funext σ
    simp only [expDifference,Finset.prod_div_distrib,Finset.prod_const,Finset.sum_apply]
    rw [Finset.prod_sub (fun _ => (1 : ℝ)) (fun i => Real.exp (-(δ * C i σ))) E,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    simp only [F,W,Pi.smul_apply,smul_eq_mul,Finset.prod_const_one,mul_one,div_mul_eq_mul_div]
  rw [he]
  exact ZeroCross.sum hr E.powerset F
    (fun t ht => (hw t (Finset.mem_powerset.mp ht)).const_smul _) hV.memLp
    (fun t ht => (hzero t (Finset.mem_powerset.mp ht)).smul _)

theorem zeroCross_pathProduct (hr : IsReflectionPositiveState μ) (hβ : 0 < β)
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (E : Finset ι) (C : ι → SpinConfiguration N → ℝ)
    (hC : ∀ i ∈ E, IsLocalL2 μ (Metric.closedBall 0 r) (C i))
    (hb : ∀ i ∈ E, ∀ σ, |C i σ| ≤ 1)
    (hz : ∀ d : ι → ℝ, (∀ i, d i ∈ Set.Icc 0 (β/2)) →
      ZeroCross μ (fun σ => Real.exp (-(∑ i ∈ E, d i * C i σ))) V) :
    ZeroCross μ (fun σ => ∏ i ∈ E, C i σ) V := by
  let δ (n : ℕ) := min (β/2) (1 / ((n : ℝ)+1))
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hsmall (n : ℕ) : δ n ≤ 1 :=
    (min_le_right _ _).trans (div_le_one_of_le₀ (by simp) (by positivity))
  have ht : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => hδ n)⟩
    exact squeeze_zero (fun n => (hδ n).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ZeroCross.of_bounded_ae hr (local_product E C hC hb id continuous_id 1 (fun _ h => h))
    hV (U' := fun n σ => ∏ i ∈ E, expDifference (δ n) (C i σ)) ?_ ?_ (2^E.card) ?_ ?_
  · exact fun n => local_product E C hC hb (expDifference (δ n))
      (by unfold expDifference; fun_prop) 2 (fun _ => abs_expDifference_le (hδ n) (hsmall n))
  · exact fun n => zeroCross_expDifference hr hV E C hC hb hz (hδ n) (min_le_left _ _)
  · exact fun n => ae_of_all _ fun σ => abs_prod_le E fun i hi =>
      abs_expDifference_le (hδ n) (hsmall n) (hb i hi σ)
  · exact ae_of_all _ fun σ => tendsto_finsetProd E fun i _ =>
      (tendsto_expDifference (C i σ)).comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
