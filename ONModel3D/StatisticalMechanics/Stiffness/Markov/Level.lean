module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Step
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Cylinder

/-! The chain of layers keeps the mean spin, so it converges to a stationary
Gibbs state which is determined by its mean. In the limit the conditional
mean of one layer given the whole past reads only the preceding layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open LayerChain CenterPlane
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}

/-- A stationary Gibbs state which is determined by its mean spin. -/
structure Determined (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  stationary : IsTranslationInvariant μ
  gibbs : IsGibbsState β μ
  unique : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν →
    magnetization ν = magnetization μ → ν = μ

theorem inner_magnetization (v : SpinSpace N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ⟪v,magnetization ν⟫_ℝ = ∫ σ, ⟪v,(σ 0).val⟫_ℝ ∂ν.toMeasure :=
  ((innerSL ℝ v).integral_comp_comm ((continuous_subtypeVal.comp (continuous_apply (0:Site)))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem Determined.tendsto_approximation (h : Determined β μ) (k : Fin 3) (hz : IsGibbsState 0 ρ) :
    Tendsto (fun n => rooted n (approximation k (2*n) h.stationary h.gibbs hz)) atTop (𝓝 μ) := by
  let u (n : ℕ) := approximation k (2*n) h.stationary h.gibbs hz
  have hb (n : ℕ) := approximation_bound k (2*n) h.stationary h.gibbs hz
  refine tendsto_nhds_of_unique_mapClusterPt fun ν hc => h.unique ν
    (stationary_of_rooted_cluster (u := u) hc) (gibbs_of_rooted_cluster (u := u) h.gibbs hb hc) ?_
  refine ext_inner_left ℝ fun v => ?_
  let G : C(SpinConfiguration N,ℝ) := ⟨fun σ => ⟪v,(σ 0).val⟫_ℝ,
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply 0))⟩
  have hG (n : ℕ) : (∫ σ, G σ ∂(rooted n (u n)).toMeasure) = ∫ σ, G σ ∂μ.toMeasure := by
    have hpos : ((box n).card:ℝ) ≠ 0 := by rw [PhaseDiagram.Pressure.box_card]; positivity
    rw [integral_rooted n (u n) G.continuous,div_eq_iff hpos,
      Finset.sum_congr rfl fun x hx => integral_root k h.stationary h.gibbs hz hx (F := G) ?_,
      Finset.sum_const,nsmul_eq_mul,mul_comm]
    intro σ τ he
    have h0 : (0 : Site) ∈ strip k (2*n+1) x 0 :=
      ⟨rfl,by
        rw [add_zero]
        exact monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ (by omega) hx⟩
    exact congrArg (fun s : Spin N => ⟪v,s.val⟫_ℝ) (he 0 h0)
  rw [inner_magnetization,inner_magnetization]
  exact (isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap G) continuous_const)
    |>.mem_of_mapClusterPt hc (Eventually.of_forall hG)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
