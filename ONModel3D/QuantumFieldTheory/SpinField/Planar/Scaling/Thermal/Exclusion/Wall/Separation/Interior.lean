module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Refresh

/-! Redrawing the exterior of a finite volume given its rim
preserves the whole vacuum law, also for merely measurable scores.
We prove this directly from the finite Gibbs kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)

variable {X : Reading} {A : Finset Site}

private theorem refresh_pattern (A : Finset Site) (hx : Valid X) (σ : Spin) :
    refresh A X σ =
      ∫ η, X (fillRegion A σ η) ∂(patternLaw betaChi A (fun x => (σ x).val)).toMeasure := by
  rw [refresh,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill A σ).measurable.aemeasurable hx.1.aestronglyMeasurable]

private theorem outside_rim (x : Site) (hx : x ∈ rim A) : x ∉ A :=
  (Finset.mem_sdiff.mp hx).2

private theorem refresh_paste (hx : Valid X) (σ τ : Spin)
    (he : ∀ x ∈ rim A, σ x = τ x) :
    (∫ η, X (paste (A : Set Site) (fillRegion A σ η,τ))
      ∂(patternLaw betaChi A (fun x => (σ x).val)).toMeasure) = refresh A X τ := by
  classical
  let Y : Reading := fun ξ => X (paste A (ξ,τ))
  have hy : Valid Y := ⟨hx.1.comp ((paste_measurable A).comp
    (measurable_id.prodMk measurable_const)),fun _ => hx.2 _⟩
  have hd : DependsOn Y (A : Set Site) := by
    intro ξ ζ h
    exact congrArg X (dependsOn_keep (A : Set Site) τ h)
  have ht : refresh A Y σ = refresh A Y τ := by
    refine refresh_scope A hy hd (fun x hu => ?_)
    exact he x (hu.resolve_left (fun h => h.2 h.1))
  refine (refresh_pattern A hy σ).symm.trans (ht.trans ?_)
  rw [refresh_pattern A hy,refresh_pattern A hx]
  refine integral_congr_ae (.of_forall fun η => congrArg X ?_)
  funext x
  by_cases hu : x ∈ A
  · exact keep_mem _ _ hu
  simp [paste,keep,fillRegion,hu]

private theorem refresh_average (A : Finset Site) (hx : Valid X) (σ : Spin) :
    refresh A (average A (rim A) X) σ =
      ∫ τ, (∫ η, X (paste (A : Set Site) (fillRegion A σ η,τ))
        ∂(patternLaw betaChi A (fun x => (σ x).val)).toMeasure) ∂redraw (rim A) σ := by
  rw [refresh_pattern _ (average_valid _ _ hx)]
  let Z := fun η τ => X (paste (A : Set Site) (fillRegion A σ η,τ))
  have hm : Measurable (Function.uncurry Z) := hx.1.comp ((paste_measurable A).comp
    (((continuous_fill A σ).measurable.comp measurable_fst).prodMk measurable_snd))
  have hi : Integrable (Function.uncurry Z)
      ((patternLaw betaChi A (fun x => (σ x).val)).toMeasure.prod (redraw (rim A) σ)) :=
    .of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hx.abs _)
  refine Eq.trans ?_ (integral_integral_swap hi)
  refine integral_congr_ae (.of_forall fun η => ?_)
  have he : redraw (rim A) (fillRegion A σ η) = redraw (rim A) σ := by
    refine redraw_on _ fun x h => ?_
    rw [fillRegion,dite_eq_right (outside_rim x h)]
  simp only [average,he]

theorem vacuum_exterior (A : Finset Site) (hx : Valid X) :
    (∫ σ, average A (rim A) X σ ∂vacuum) = ∫ σ, X σ ∂vacuum := by
  have h₁ : ∀ᵐ z ∂jointDraw (rim A), ∀ x ∈ rim A, z.1 x = z.2 x := by
    exact ae_all_iff.mpr fun x => ae_all_iff.mpr fun hx => redraw_same _ x hx
  have h₂ : ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw (rim A) σ, ∀ x ∈ rim A, σ x = τ x :=
    Measure.ae_ae_of_ae_compProd h₁
  have he : refresh A (average A (rim A) X) =ᵐ[vacuum]
      predictOld (rim A) (refresh A X) := by
    filter_upwards [h₂] with σ hσ
    rw [refresh_average A hx]
    exact integral_congr_ae (hσ.mono fun τ ht => refresh_paste hx σ τ ht)
  have hg := XY.freeState_gibbs betaChi
  refine (integral_update_of_gibbs hg A ((average_valid _ _ hx).int vacuum)).trans ?_
  refine (integral_congr_ae he).trans ?_
  refine (integral_congr_ae (predictOld_eq _ (refresh_valid A hx)).symm).trans ?_
  exact (integral_condExp (StatisticalMechanics.CenterPlane.observed_le _ _)).trans
    (integral_update_of_gibbs hg A (hx.int vacuum)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
