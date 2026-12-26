module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Local

/-! A transported well tests the second point. Cell integration and dominated
convergence need no estimate on the rate of convergence of the contraction at that point. -/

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
  {L R : ℕ} {p q : Space} {ε : ℝ}

open Metric Set

theorem shell_weight (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ), 1 ≤ R → ∀ (θ : Equiv.Perm Site) (x : Site),
      |(R:ℝ) ^ 3 * (shell L ε p R).mapDomain θ x| ≤ M := by
  obtain ⟨K,hK,h1⟩ := exists_well_bound
  refine ⟨K / ε ^ 2,by positivity,fun R hR θ x => ?_⟩
  obtain ⟨y,rfl⟩ := θ.surjective x
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [Finsupp.mapDomain_apply_of_injective θ.injective,shell,sample_eq hR (well_ball hε hp),
    mul_div_cancel₀ _ (pow_pos hR' 3).ne']
  exact h1 ε hε _

theorem carried_sum (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L)
    (θ : ℕ → Equiv.Perm Site) (he : ∀ R : ℕ, 1 ≤ R → Carries R (θ R) p q)
    (F : ℕ → Site → ℝ) (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ x : Site, ε / 2 ≤ ‖point R x - q‖ → ‖point R x - q‖ ≤ 2 * ε → |F R x| ≤ C)
    (ht : ∀ y, ε / 4 ≤ ‖y - q‖ → ‖y - q‖ ≤ 3 * ε →
      Tendsto (fun R => F R (corner R y)) atTop (𝓝 0)) :
    Tendsto (fun R => ∑ x ∈ ((shell L ε p R).mapDomain (θ R)).support,
      (shell L ε p R).mapDomain (θ R) x * F R x) atTop (𝓝 0) := by
  obtain ⟨C,hC,h1⟩ := hb
  obtain ⟨M,hM,h2⟩ := shell_weight hε hp
  let v (R : ℕ) := (shell L ε p R).mapDomain (θ R)
  let G (R : ℕ) (x : Site) := (R:ℝ)^3 * (v R x * F R x)
  have h3 : ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ ∀ y, corner R y ∈ (v R).support →
      (ε/2 ≤ ‖point R (corner R y) - q‖ ∧ ‖point R (corner R y) - q‖ ≤ 2*ε) ∧
        (ε/4 ≤ ‖y - q‖ ∧ ‖y - q‖ ≤ 3*ε) := by
    filter_upwards [half_small (half_pos hε)] with R hR
    refine ⟨hR.1,fun y hy => ?_⟩
    obtain ⟨h4,h5⟩ := carried_near hε (he R hR.1) hy
    have h6 := (Tensor.norm_corner_le hR.1 y).trans hR.2
    have h7 := norm_sub_le_norm_sub_add_norm_sub (point R (corner R y)) y q
    have h8 := norm_sub_le_norm_sub_add_norm_sub y (point R (corner R y)) q
    rw [norm_sub_rev y (point R (corner R y))] at h8
    have h9 : 4 / (R:ℝ) ≤ ε / 2 := by
      rw [show (4:ℝ) = 2 * 2 by norm_num,mul_div_assoc]
      linarith [hR.2]
    constructor <;> constructor <;> linarith
  have h4 (R : ℕ) (x : Site) (hx : x ∉ (v R).support) : G R x = 0 := by
    simp only [G,Finsupp.notMem_support_iff.mp hx,zero_mul,mul_zero]
  have h5 : Tendsto (fun R => ∫ y, G R (corner R y)) atTop (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((closedBall q (3*ε)).indicator fun _ => M * C) ?_ ?_ ?_ ?_
    · exact .of_forall fun R =>
        ((measurable_of_countable (G R)).comp (Tensor.measurable_corner R)).aestronglyMeasurable
    · filter_upwards [h1,h3] with R h6 h7
      refine .of_forall fun y => ?_
      by_cases hy : corner R y ∈ (v R).support
      · obtain ⟨⟨hl,hr⟩,_,h8⟩ := h7.2 y hy
        have h9 : y ∈ closedBall q (3*ε) := by rwa [mem_closedBall,dist_eq_norm]
        dsimp only [G]
        rw [indicator_of_mem h9,Real.norm_eq_abs,← mul_assoc,abs_mul]
        exact mul_le_mul (h2 R h7.1 _ _) (h6 _ hl hr) (abs_nonneg _) hM.le
      · rw [h4 R _ hy,norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg hM.le hC) _
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    · refine .of_forall fun y => ?_
      by_cases hy : ε / 4 ≤ ‖y - q‖ ∧ ‖y - q‖ ≤ 3 * ε
      · have h6 := (ht y hy.1 hy.2).abs.const_mul M
        rw [abs_zero,mul_zero] at h6
        refine (tendsto_zero_iff_abs_tendsto_zero _).mpr <| squeeze_zero'
          (.of_forall fun _ => abs_nonneg _) ?_ h6
        filter_upwards [h3] with R h7
        dsimp only [G,Function.comp_apply]
        rw [← mul_assoc,abs_mul]
        exact mul_le_mul_of_nonneg_right (h2 R h7.1 _ _) (abs_nonneg _)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h3] with R h6
        exact (h4 R _ (fun hx => hy (h6.2 y hx).2)).symm
  rw [integral_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  simp only [G,integral_const_mul,v]
  exact (Tensor.sum_eq_integral hR (fun x hx =>
    (congrArg (· * F R x) (Finsupp.notMem_support_iff.mp hx)).trans (zero_mul _))).symm


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
