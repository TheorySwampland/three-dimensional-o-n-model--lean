module

public import ONModel3D.StatisticalMechanics.CenterKernel.Label
public import ONModel3D.StatisticalMechanics.CenterKernel.Expected
public import ONModel3D.StatisticalMechanics.CenterKernel.Increment
public import ONModel3D.StatisticalMechanics.CenterKernel.Cost

/-! For any coupling of a strip containing both layers, the squared
mean separation of their binary labels is bounded by the displacement
and a single increment. See center-kernel/latent.md, lines 48–63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {T : Finset Site} {I : Finset LatticeBond}
    {J : Finset Site} {π : ProbabilityMeasure (Pattern N J × Pattern N J)}

theorem Cut.step (h : Cut D S T U V) (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β)
    {ω τ : SpinConfiguration N}
    (hπ : Plan J (volumeLaw β U 0 ω) (volumeLaw β V 0 τ) π)
    (hj : S ∪ T ⊆ J) (hb : D ⊆ B) (ht : S ∪ T ⊆ B)
    {s : SpinConfiguration N → ℝ}
    (hs : Posterior B (volumeLaw β U 0 ω) (volumeLaw β V 0 τ) s)
    {t : ℝ} (hp : 0 < t) :
    let μ := volumeLaw β U 0 ω
    let ν := volumeLaw β V 0 τ
    let r := label ρ β D U V
    score μ ν r ^ 2 ≤ 2 * β * charge π ω S T / t +
      2 * Real.exp t * (score μ ν s - score μ ν r) := by
  have hr := h.posterior hρ hβ ω τ
  have hc := continuous_total (N := N) D (bridges D U) β
  have hd := h.depends_total (N := N) β
  have hi := (h.depends_label ρ β).mono
    (Finset.coe_subset.mpr (Finset.Subset.trans Finset.subset_union_left hj))
  have he := (h.predicts hρ hβ ω τ).increment hc
    (hd.mono (Finset.coe_subset.mpr ht)) hr hs hb
  exact (hπ.loss ω hr hi (estimate ρ β D U V) hc (hd.mono (Finset.coe_subset.mpr hj)) hp).trans
    (add_le_add (div_le_div_of_nonneg_right (h.signal_cost hβ π ω) hp.le)
      (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two (Real.exp_pos _).le)))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
