module

public import ONModel3D.StatisticalMechanics.LayerBridge.Rate
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Kernel

/-! The reverse entropy in os/vector/bridge.md, lines 97–118.
The endpoint and middle row are integrated independently with their
common marginal law, while the two endpoints of the bridge coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def rowLaw (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (Pattern N B) :=
  μ.map (fun σ i => σ i.val)

theorem integral_rowLaw (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (F : C(Pattern N B,ℝ)) :
    (∫ x, F x ∂(rowLaw B μ).toMeasure) = ∫ σ, F (fun i => σ i.val) ∂μ.toMeasure := by
  have hc : Continuous (fun σ : SpinConfiguration N => fun i : ↥B => σ i.val) :=
    continuous_pi fun i => continuous_apply i.val
  exact integral_map hc.measurable.aemeasurable F.continuous.aestronglyMeasurable

theorem rowLaw_equivalent (B : Finset Site) (hg : IsGibbsState β μ) :
    (rowLaw B μ).toMeasure ≪ reference N B ∧ reference N B ≪ (rowLaw B μ).toMeasure :=
  marginal_equivalent_reference (resamplesWindow_of_gibbs hg B)

theorem integral_rowLaw_marginal (B : Finset Site) (hg : IsGibbsState β μ)
    (F : C(Pattern N B,ℝ)) :
    (∫ x, F x ∂(rowLaw B μ).toMeasure) =
      ∫ x, F x * windowDensity N B (β,μ) x ∂reference N B :=
  (integral_rowLaw B μ F).trans (integral_windowDensity (resamplesWindow_of_gibbs hg B) F)

variable (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ)

theorem middle_eq_bridge (x y : D.Row) :
    middleDensity D hβ r x y = bridge (spin N D.B hβ) r (x,y,x) := by
  rw [bridge_apply, ← sq]
  rfl

theorem reverseEntropy_rowLaw :
    reverseEntropy D.B hβ D.μ r =
      ∫ x, ∫ y, Real.log (D.marginal y) - Real.log (bridge (spin N D.B hβ) r (x,y,x))
        ∂(rowLaw D.B D.μ).toMeasure ∂(rowLaw D.B D.μ).toMeasure := by
  rw [reverseEntropy_eq, endpointMean, ← integral_const_mul]
  refine (integral_rowLaw D.B D.μ ((2:ℝ) • endpoint D hβ r)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.smul_apply, smul_eq_mul, endpoint_eq]
  let F : C(D.Row,ℝ) :=
    ⟨fun y => Real.log (D.marginal y) - Real.log (middleDensity D hβ r x y),
      (D.marginal.continuous.log (fun y => (D.marginal_pos y).ne')).sub
        ((middleDensity D hβ r x).continuous.log fun y => (middleDensity_pos D hβ r x y).ne')⟩
  simp_rw [← middle_eq_bridge D hβ r]
  exact (integral_rowLaw_marginal D.B D.gibbs F).symm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
end
