module

public import ONModel3D.StatisticalMechanics.LayerChain.Formula
public import ONModel3D.StatisticalMechanics.LayerChain.Uniform

/-! The three-layer projection formula at a fixed temperature for the
unique stationary Gibbs measure, center-plane/short.md, lines 7–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open CenterPlane

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {k : Fin 3} {h : ℤ} {F G H : C(SpinConfiguration N,ℝ)}

def OnLevel (k : Fin 3) (h : ℤ) (F : C(SpinConfiguration N,ℝ)) : Prop :=
  ∃ S : Finset Site, (∀ x ∈ S, x k = h) ∧ DependsOn (⇑F) (S : Set Site)

theorem OnLevel.eventually_strip (hF : OnLevel k h F) :
    ∀ᶠ n in atTop, ∀ x ∈ box n, DependsOn (⇑F) (strip k (2*n+1) x h) := by
  obtain ⟨S,hs,hd⟩ := hF
  filter_upwards [eventually_interior S] with n hn x hx
  exact hd.mono fun z hz => ⟨hs z hz,hn x hx ((mem_move x z).mpr hz)⟩

theorem abs_root_error {n : ℕ} {f : Site → ℝ} {a ε : ℝ}
    (h : ∀ x ∈ box n, |f x - a| ≤ ε) :
    |(∑ x ∈ box n, f x) / ((box n).card:ℝ) - a| ≤ ε := by
  have hpos : 0 < ((box n).card:ℝ) := by rw [PhaseDiagram.Pressure.box_card]; positivity
  have hh := (Finset.abs_sum_le_sum_abs (fun x => f x - a) (box n)).trans
    (Finset.sum_le_sum h)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos,mul_comm ε]
  exact hh

theorem integral_three_levels (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ)
    (hF : OnLevel k (-1) F) (hG : OnLevel k 0 G) (hH : OnLevel k 1 H) :
    (∫ σ, F σ * G σ * H σ ∂μ.toMeasure) =
      conditionalProduct μ.toMeasure (observed N (plane k)) F G H := by
  obtain ⟨ρ,hz⟩ := exists_gibbs N 0
  let A : C(SpinConfiguration N,ℝ) := F * G * H
  have htend := ((ProbabilityMeasure.continuous_integral_continuousMap A).tendsto μ).comp
    (tendsto_approximation k ht hg hz hu)
  refine tendsto_nhds_unique htend (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [hF.eventually_strip,hG.eventually_strip,hH.eventually_strip,
    eventually_conditionalProduct μ k F G H (half_pos hε)] with n hf hG' hh hc
  dsimp only [Function.comp_apply]
  rw [integral_rooted _ _ A.continuous, Real.dist_eq]
  refine lt_of_le_of_lt (abs_root_error ?_) (half_lt_self hε)
  intro x hx
  simp only [A,ContinuousMap.mul_apply]
  rw [strip_formula k ht hg hz hx F G H (hf x hx) (hG' x hx) (hh x hx)]
  exact hc x hx

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
