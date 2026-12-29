module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Pair

/-! Joint true-spin readings over three disjoint blocks, using
Haar coordinates with the middle block available for conditioning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics MeasureTheory Finset
open StatisticalMechanics.PhaseDiagram (joinSpins_preserving)
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {N : ℕ+} {β : ℝ} {Ω Z U V : Finset Site} (ν : ProbabilityMeasure (SpinConfiguration N))

def tripleCoords (hZV : Disjoint Z V) :
    (Pattern N Z × Pattern N U × Pattern N V) ≃ᵐ (Pattern N (Z ∪ V) × Pattern N U) :=
  ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.prodAssoc.symm.trans ((join hZV).prodCongr (MeasurableEquiv.refl _)))

private theorem tripleCoords_apply (hZV : Disjoint Z V)
    (x : Pattern N Z × Pattern N U × Pattern N V) :
    tripleCoords hZV x = (join hZV (x.1,x.2.2),x.2.1) := rfl

theorem tripleCoords_preserving (hZV : Disjoint Z V) :
    MeasurePreserving (tripleCoords (N := N) (U := U) hZV)
      ((reference N Z).prod ((reference N U).prod (reference N V)))
      ((reference N (Z ∪ V)).prod (reference N U)) := by
  have h₁ := (MeasurePreserving.id (reference N Z)).prod
    (Measure.measurePreserving_swap (μ := reference N U) (ν := reference N V))
  have h₂ := (measurePreserving_prodAssoc (reference N Z) (reference N V) (reference N U)).symm
  have h₃ := (joinSpins_preserving N (Equiv.Finset.union Z V hZV)).prod
    (MeasurePreserving.id (reference N U))
  exact h₃.comp (h₂.comp h₁)

def tripleDensity (β : ℝ) (hZV : Disjoint Z V) (hU : Disjoint (Z ∪ V) U) :
    C(Pattern N Z × Pattern N U × Pattern N V,ℝ) :=
  (pairDensity ν β hU).comp ⟨tripleCoords hZV,
    ((continuous_join hZV).comp (continuous_fst.prodMk continuous_snd.snd)).prodMk
      continuous_snd.fst⟩

theorem triple_positive (hZV : Disjoint Z V) (hU : Disjoint (Z ∪ V) U)
    (x : Pattern N Z × Pattern N U × Pattern N V) : 0 < tripleDensity ν β hZV hU x :=
  pair_positive ν hU (tripleCoords hZV x)

theorem triple_integral (hν : InRegion β Ω ν) (hZ : Z ⊆ Ω) (hU : U ⊆ Ω) (hV : V ⊆ Ω)
    (hZV : Disjoint Z V) (hU' : Disjoint (Z ∪ V) U) {F : Pattern N Z × Pattern N U × Pattern N V → ℝ}
    (hF : Measurable F) :
    (∫ σ, F (read Z σ,read U σ,read V σ) ∂ν.toMeasure) =
      ∫ x, F x * tripleDensity ν β hZV hU' x
        ∂(reference N Z).prod ((reference N U).prod (reference N V)) := by
  let j := tripleCoords (N := N) (U := U) hZV
  let G := F ∘ j.symm
  have hG : Measurable G := hF.comp j.symm.measurable
  have he (σ : SpinConfiguration N) : G (read (Z ∪ V) σ,read U σ) =
      F (read Z σ,read U σ,read V σ) := by
    change F (j.symm (read (Z ∪ V) σ,read U σ)) = _
    have hj : j (read Z σ,read U σ,read V σ) = (read (Z ∪ V) σ,read U σ) :=
      (tripleCoords_apply hZV _).trans (congrArg (fun x => (x,read U σ)) (join_read hZV σ))
    rw [← hj,j.symm_apply_apply]
  simp_rw [← he]
  rw [pair_integral ν hν (Finset.union_subset hZ hV) hU hU' hG]
  refine ((tripleCoords_preserving (N := N) (U := U) hZV).integral_comp'
    (fun x => G x * pairDensity ν β hU' x)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  change F (j.symm (j x)) * pairDensity ν β hU' (j x) = _
  rw [j.symm_apply_apply]
  rfl

theorem triple_marginal (hν : InRegion β Ω ν) (hZ : Z ⊆ Ω) (hU : U ⊆ Ω) (hV : V ⊆ Ω)
    (hZV : Disjoint Z V) (hU' : Disjoint (Z ∪ V) U) (z : Pattern N Z) (v : Pattern N V) :
    (∫ u, tripleDensity ν β hZV hU' (z,u,v) ∂reference N U) = pairDensity ν β hZV (z,v) :=
  pair_marginal_left ν hν (Finset.union_subset hZ hV) hU hU' (join hZV (z,v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
