module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Kernel

/-! Two redraws commute on every observation that reads no site
replaced by both kernels. Each control set is retained by the other
kernel. This is a pointwise identity, valid under any initial law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics

variable {X : Reading} {A R G J E : Set Site}

private theorem paste_exchange (hx : DependsOn X E) (he : E ⊆ A ∪ G) (σ τ ζ : Spin) :
    X (paste A (paste G (σ,τ),ζ)) = X (paste G (paste A (σ,ζ),τ)) := by
  classical
  refine hx fun x h => ?_
  rcases he h with ha | hg
  · by_cases hg : x ∈ G <;> simp [paste,keep,ha,hg]
  by_cases ha : x ∈ A <;> simp [paste,keep,ha,hg]

theorem average_commute (hx : Valid X) (hd : DependsOn X E) (he : E ⊆ A ∪ G)
    (hr : R ⊆ G) (hj : J ⊆ A) (σ : Spin) :
    average G J (average A R X) σ = average A R (average G J X) σ := by
  have h₁ (τ) : redraw R (paste G (σ,τ)) = redraw R σ :=
    redraw_on _ fun _ h => keep_mem _ _ (hr h)
  have h₂ (τ) : redraw J (paste A (σ,τ)) = redraw J σ :=
    redraw_on _ fun _ h => keep_mem _ _ (hj h)
  let Z := fun τ ζ => X (paste G (paste A (σ,ζ),τ))
  have hm : Measurable (Function.uncurry Z) := hx.1.comp ((paste_measurable G).comp
    (((paste_measurable A).comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst))
  have hi : Integrable (Function.uncurry Z) ((redraw J σ).prod (redraw R σ)) :=
    .of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact hx.abs _)
  simp only [average,h₁,h₂,paste_exchange hd he]
  exact integral_integral_swap hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
