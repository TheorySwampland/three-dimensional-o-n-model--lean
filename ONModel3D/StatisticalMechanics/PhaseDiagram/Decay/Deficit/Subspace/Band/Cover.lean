module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Triangle

/-! Restriction of a conditional tensor to a union of finite rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory ProbabilityTheory Table.Moment

variable {Ω I J K : Type} [MeasurableSpace Ω] [Fintype I] [Fintype K]
    {μ : Measure Ω} {κ : Kernel Ω Ω} {U : I → Ω → ℝ} {F : J → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem sum_cover {S : Finset J} {V : K → Finset J} {g : J → ℝ} (hg : ∀ j, 0 ≤ g j)
    (h : ∀ j ∈ S, g j ≠ 0 → ∃ k, j ∈ V k) :
    (∑ j : ↥S, g j.val) ≤ ∑ k, ∑ j : ↥(V k), g j.val := by
  classical
  simp_rw [sum_coe_sort]
  refine le_trans (b := ∑ j ∈ S, ∑ k, if j ∈ V k then g j else 0) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hn (k) (_ : k ∈ univ) : 0 ≤ if j ∈ V k then g j else 0 := by
      split
      · exact hg j
      · rfl
    by_cases hz : g j = 0
    · exact hz.le.trans (sum_nonneg hn)
    obtain ⟨k, hk⟩ := h j hj hz
    exact (ite_eq_left hk).symm.le.trans (single_le_sum hn (mem_univ k))
  · rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).2) (fun j _ _ => hg j)

theorem energy_cover {S : Finset J} {V : K → Finset J}
    (h : ∀ j ∈ S, F j ≠ 0 → ∃ k, j ∈ V k) (κ : Kernel Ω Ω) (U : I → Ω → ℝ)
    (a : ℕ) (σ : Ω) :
    energy κ U (fun j : ↥S => F j.val) a σ ≤
      ∑ k, energy κ U (fun j : ↥(V k) => F j.val) a σ := by
  unfold energy
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun v _ => sum_cover (g := fun y =>
    (∫ s, (∏ e, (U (v e) s - ∫ t, U (v e) t ∂κ σ)) * F y s ∂κ σ)^2)
    (fun _ => sq_nonneg _) fun j hj hn => h j hj ?_
  intro hz
  simp [hz] at hn

theorem energyNorm_cover [IsFiniteMeasure μ] [IsMarkovKernel κ] {S : Finset J}
    {V : K → Finset J} {a : ℕ} {b : ℝ} (hU : ∀ i, Bounded (U i)) (hF : ∀ j, Bounded (F j))
    (h : ∀ j ∈ S, F j ≠ 0 → ∃ k, j ∈ V k) (hb : 0 ≤ b)
    (hn : ∀ k, energyNorm μ κ U (fun j : ↥(V k) => F j.val) a ≤ b) :
    energyNorm μ κ U (fun j : ↥S => F j.val) a ≤ (Fintype.card K:ℝ) * b := by
  have hi (W : Finset J) := energy_bounded κ hU (fun j : ↥W => hF j.val) a
  have h₁ := integral_mono ((hi S).integrable μ) ((Bounded.sum univ
    (fun k => hi (V k))).integrable μ) (energy_cover h κ U a)
  rw [integral_finsetSum _ fun k _ => (hi (V k)).integrable μ] at h₁
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h₁.trans ?_⟩
  refine le_trans (b := ∑ _ : K, b^2) (sum_le_sum fun k _ =>
    (Real.sqrt_le_iff.mp (hn k)).2) ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide) _)
    (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
