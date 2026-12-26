module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Point

/-! An eventual pointwise estimate almost everywhere suffices for testing a
fixed window. Only the excess above the desired bound needs dominated convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Metric Set

variable {L : ℕ} {M B K : ℝ} {φ : Space → ℝ} {F : ℕ → Site → ℝ}

def excess (M : ℝ) (v : Site →₀ ℝ) (F : Site → ℝ) (x : Site) :=
  |v x| * max (|F x| - M) 0

theorem excess_sum (hM : 0 < M) (hB : 0 < B) (hK : 0 < K) (hφ : ∀ x, |φ x| ≤ K)
    (hw : ∀ᶠ R : ℕ in atTop, ((sample R L φ).sum fun _ r => |r|) ≤ B)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ x ∈ (sample R L φ).support, |F R x| ≤ C)
    (ht : ∀ᵐ y : Space, y ∈ tsupport φ → ∀ᶠ R in atTop, |F R (corner R y)| ≤ M) :
    ∀ᶠ R : ℕ in atTop,
      |∑ x ∈ (sample R L φ).support, sample R L φ x * F R x| ≤ 2 * M * B := by
  obtain ⟨C,hC,h1⟩ := hb
  let v (R : ℕ) := sample R L φ
  let G (R : ℕ) := excess M (v R) (F R)
  have h2 (R x) (hx : x ∉ (v R).support) : G R x = 0 := by
    simp only [G,excess,Finsupp.notMem_support_iff.mp hx,abs_zero,zero_mul]
  have h3 (R : ℕ) (hR : 1 ≤ R) (x) (hx : x ∈ (v R).support) (h : |F R x| ≤ C) :
      ‖(R:ℝ)^3 * G R x‖ ≤ K * C := by
    have hr : (0:ℝ) < R := by exact_mod_cast hR
    have hv : (R:ℝ)^3 * |v R x| ≤ K := by
      dsimp only [v]
      rw [sample_apply,ite_eq_left (sample_support hx).1,abs_div,abs_of_pos (pow_pos hr 3),
        mul_div_cancel₀ _ (pow_pos hr 3).ne']
      exact hφ _
    dsimp only [G,excess]
    rw [Real.norm_of_nonneg (by positivity),← mul_assoc]
    exact mul_le_mul hv (max_le (by linarith) hC.le) (le_max_right _ _) hK.le
  have h4 : Tendsto (fun R : ℕ => ∫ y, (R:ℝ)^3 * G R (corner R y)) atTop
      (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0:Space) (2*L+2)).indicator fun _ => K * C) ?_ ?_ ?_ ?_
    · exact .of_forall fun R => ((measurable_of_countable (fun x => (R:ℝ)^3 * G R x)).comp
        (Tensor.measurable_corner R)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1,h1] with R hR hr
      refine .of_forall fun y => ?_
      by_cases hy : corner R y ∈ (v R).support
      · have h5 : y ∈ closedBall (0:Space) (2*L+2) := by
          have hr' : (1:ℝ) ≤ R := by exact_mod_cast hR
          have h6 := (Tensor.norm_corner_le hR y).trans (div_le_self zero_le_two hr')
          rw [norm_sub_rev] at h6
          rw [mem_closedBall_zero_iff]
          linarith [Tensor.norm_point_le hR (sample_support hy).1,
            norm_le_norm_sub_add y (point R (corner R y))]
        rw [indicator_of_mem h5]
        exact h3 R hR _ hy (hr _ hy)
      · rw [h2 _ _ hy,mul_zero,norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg hK.le hC.le) _
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    · filter_upwards [ht] with y hy
      refine tendsto_const_nhds.congr' ?_
      by_cases h : y ∈ tsupport φ
      · filter_upwards [hy h] with R hR
        simp only [G,excess,max_eq_right (sub_nonpos.mpr hR),mul_zero]
      · have ht' : Tendsto (fun R => point R (corner R y)) atTop (𝓝 y) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
            (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat 2))
          exact (eventually_ge_atTop 1).mono fun R hR => Tensor.norm_corner_le hR y
        filter_upwards [ht'.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds h)] with R hR
        rw [h2 R _ (fun hx => hR (sample_support hx).2),mul_zero]
  rw [integral_zero] at h4
  filter_upwards [hw,h4.eventually_le_const (mul_pos hM hB),eventually_ge_atTop 1] with R hR h5 hr
  have h6 : ∑ x ∈ (v R).support, G R x ≤ M * B := by
    rw [Tensor.sum_eq_integral hr (h2 R)]
    rwa [integral_const_mul] at h5
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h7 : ∑ x ∈ (v R).support, |v R x * F R x| ≤
      M * ((v R).sum fun _ r => |r|) + ∑ x ∈ (v R).support, G R x := by
    rw [Finsupp.sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul,mul_comm M]
    dsimp only [G,excess]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (|F R x| - M) 0]) (abs_nonneg _)
  exact h7.trans ((add_le_add (mul_le_mul_of_nonneg_left hR hM.le) h6).trans_eq (by ring))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
