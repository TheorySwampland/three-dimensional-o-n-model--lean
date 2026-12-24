module

public import ONModel3D.StatisticalMechanics.LayerChain.Wall

/-! Tests on an arbitrary set of sites are limits of tests on its finite
subsets. A vanishing integral against all of the latter extends to all
continuous tests on the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {U : Set Site} {μ : Measure (SpinConfiguration N)}

/-- A continuous test which reads finitely many sites of `U`. -/
def IsCylinder (U : Set Site) (T : C(SpinConfiguration N,ℝ)) : Prop :=
  ∃ S : Finset Site, (S : Set Site) ⊆ U ∧ DependsOn (⇑T) (S : Set Site)

theorem IsCylinder.dependsOn {T : C(SpinConfiguration N,ℝ)} (h : IsCylinder U T) :
    DependsOn (⇑T) U := by
  obtain ⟨S,hs,hd⟩ := h
  exact hd.mono hs

theorem integral_zero_of_cylinder {Z : SpinConfiguration N → ℝ} (hi : Integrable Z μ)
    (h : ∀ T : C(SpinConfiguration N,ℝ), IsCylinder U T → (∫ σ, T σ * Z σ ∂μ) = 0)
    (T : C(SpinConfiguration N,ℝ)) (hd : DependsOn (⇑T) U) : (∫ σ, T σ * Z σ ∂μ) = 0 := by
  classical
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let S (n : ℕ) := (box n).filter (· ∈ U)
  let A (n : ℕ) := T.comp (keep (S n : Set Site) τ)
  have he (n : ℕ) : IsCylinder U (A n) :=
    ⟨S n,fun _ hx => (Finset.mem_filter.mp hx).2,fun _ _ hr =>
      congrArg T (dependsOn_keep _ τ hr)⟩
  have ht (σ : SpinConfiguration N) : Tendsto (fun n => A n σ) atTop (𝓝 (T σ)) := by
    have ha : Tendsto (fun n => keep (S n : Set Site) τ σ) atTop (𝓝 (keep U τ σ)) := by
      apply tendsto_pi_nhds.mpr
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_subset_box {x}] with n hn
      have hx := hn (Finset.mem_singleton_self x)
      simp [keep,S,hx]
    rw [← hd (x := keep U τ σ) (y := σ) (fun _ hx => keep_mem τ σ hx)]
    exact (T.continuous.tendsto _).comp ha
  have hlim : Tendsto (fun n => ∫ σ, A n σ * Z σ ∂μ) atTop (𝓝 (∫ σ, T σ * Z σ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => ‖T‖ * ‖Z σ‖)
      (fun n => (A n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (hi.norm.const_mul _) (fun n => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => (ht σ).mul tendsto_const_nhds)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (T.norm_coe_le_norm _) (norm_nonneg _)
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h (A n) (he n)).symm))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
