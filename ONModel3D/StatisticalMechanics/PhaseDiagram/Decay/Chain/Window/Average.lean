module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Table

/-! Pass from the one-window contraction to the average of the contraction
errors over all remaining windows. -/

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
  {n R L : ℕ} {φ : Space → ℝ} {w : Fin n → Space → ℝ} {p : Fin n → Space}
  {F : ℕ → (Fin n → Site) → ℝ} {b : Fin n → Bool} {g : Fin n → Fin N → ℝ} {f : Fin N → ℝ}

open Metric Set
open Duration (tables)

theorem cell_limit (hw : ∀ k, Window L (w k))
    (ht : Inside w p → Tendsto (fun R => F R (corners R p)) atTop (𝓝 0)) :
    Tendsto (fun R => cellValue L R w (F R) p) atTop (𝓝 0) := by
  by_cases hp : Inside w p
  · obtain ⟨K,hK,h1⟩ := productWeight_bound hw
    have ht' := (ht hp).norm.const_mul K
    rw [norm_zero,mul_zero] at ht'
    refine squeeze_zero_norm' (.of_forall fun R => ?_) ht'
    rw [cellValue]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h1 R _) (norm_nonneg _)
    · rw [norm_zero]
      positivity
  · obtain ⟨k,hk⟩ := not_forall.mp hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(node_limit (p k)).eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hk)]
      with R hR
    have h1 : productWeight w R (corners R p) = 0 :=
      by_contra fun h => hR (productWeight_support h k)
    simp [cellValue,h1]

theorem average_limit (hw : ∀ k, Window L (w k))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ x, OnSites w R x → |F R x| ≤ C)
    (ht : ∀ᵐ p : Fin n → Space, Inside w p → Tendsto (fun R => F R (corners R p)) atTop (𝓝 0)) :
    Tendsto (fun R => average L R w (F R)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h1⟩ := hb
  obtain ⟨K,hK,h2⟩ := productWeight_bound hw
  have h3 : Tendsto (fun R => ∫ p, cellValue L R w (F R) p) atTop
      (𝓝 (∫ _ : Fin n → Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0 : Fin n → Space) (2 * L + 2)).indicator fun _ => K * C)
      (.of_forall fun R => (cell_measurable _ _ _ _).aestronglyMeasurable) ?_ ?_
      (ht.mono fun _ h => cell_limit hw h)
    · filter_upwards [eventually_ge_atTop 1,h1] with R hR h4
      refine .of_forall fun p => ?_
      rw [cellValue]
      split_ifs with hp
      · rw [indicator_of_mem (Duration.corners_bounded hR hp),Real.norm_eq_abs,abs_mul]
        by_cases he : productWeight w R (corners R p) = 0
        · rw [he,abs_zero,zero_mul]
          positivity
        · exact mul_le_mul (h2 _ _) (h4 _ (productWeight_support he)) (abs_nonneg _) hK.le
      · rw [norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg hK.le hC.le) _
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
  rw [integral_zero] at h3
  exact h3.congr' ((eventually_ge_atTop 1).mono fun _ hR => (average_eq hR _ _ _).symm)

theorem Context.average_difference (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hw : Windows L φ w) :
    Tendsto (fun R => average L R w (difference i j ν L R f φ b g)) atTop (𝓝 0) := by
  refine average_limit hw.each (H.difference_bound hf hg hw) ?_
  exact (separated_ae n 0).mono fun p hp h => H.first_window hf hg hw h hp


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
