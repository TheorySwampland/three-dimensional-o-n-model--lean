module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Order

/-! A redraw of a smaller hole preserves the reference law of
the larger redraw on the observed table. The table may contain
arbitrarily many distant angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped ProbabilityTheory Classical

variable {B J K H D : Set Site} {X : Reading}

theorem redraw_agree (J : Set Site) :
    ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw J σ, ∀ x : ↥J, σ x = τ x :=
  Measure.ae_ae_of_ae_compProd (p := fun z : Spin × Spin => ∀ x : ↥J, z.1 x = z.2 x)
    (ae_all_iff.mpr fun x => redraw_same J _ x.property)

theorem double_redraw (hb : B ⊆ H) (hk : K ⊆ J) (hj : J ∩ B ⊆ K)
    (hd : D ∩ H ⊆ B ∪ J) (hx : Valid X) (hs : DependsOn X D) :
    (∫ σ, X σ ∂replaced B K) = ∫ σ, average H J X σ ∂replaced B K := by
  have ht : ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw K σ, ∀ᵐ ζ ∂redraw J τ,
      ∀ x : ↥J, τ x = ζ x :=
    Measure.ae_ae_of_ae_comp (by rw [redraw_stationary]; exact redraw_agree J)
  rw [show replaced B K = resample vacuum B K from rfl,integral_resample _ _ _ hx,
    integral_resample _ _ _ (average_valid _ _ hx)]
  refine integral_congr_ae ?_
  filter_upwards [redraw_tower hk,redraw_agree K,ht] with σ hσ ha he
  let F := fun τ => X (paste B (σ,τ))
  have hv : Valid F := ⟨hx.1.comp ((paste_measurable B).comp
    (measurable_const.prodMk measurable_id)),fun _ => hx.2 _⟩
  change (∫ τ, F τ ∂redraw K σ) = ∫ τ, average H J X (paste B (σ,τ)) ∂redraw K σ
  have hu : (∫ τ, F τ ∂redraw K σ) = ∫ τ, predictOld J F τ ∂redraw K σ := by
    exact (congrArg (fun μ => ∫ τ, F τ ∂μ) hσ.symm).trans
      (Kernel.integral_comp (a := σ) (κ := redraw K) (η := redraw J) (f := F) (hv.int _))
  rw [hu]
  refine integral_congr_ae ?_
  filter_upwards [ha,he] with τ hτ hζ
  have hr : redraw J (paste B (σ,τ)) = redraw J τ := by
    refine redraw_on J fun x h => ?_
    by_cases hu : x ∈ B
    · rw [paste,keep_mem _ _ hu]
      exact hτ ⟨x,hj ⟨h,hu⟩⟩
    simp [paste,keep,hu]
  rw [predictOld,average,hr]
  refine integral_congr_ae ?_
  filter_upwards [hζ] with ζ hz
  refine hs fun x h => ?_
  by_cases hu : x ∈ B
  · simp [paste,keep,hu,hb hu]
  by_cases hw : x ∈ H
  · have h' := hz ⟨x,(hd ⟨h,hw⟩).resolve_left hu⟩
    simpa [paste,keep,hu,hw] using h'.symm
  simp [paste,keep,hu,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
