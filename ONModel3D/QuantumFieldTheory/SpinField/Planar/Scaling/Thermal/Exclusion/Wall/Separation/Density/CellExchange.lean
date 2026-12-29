module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellDraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tilt

/-! A conditional draw from one finite magnetic cell commutes with
the exterior update, with the latter allowed to carry a positive
weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open Recovery.Block
open Recovery.Cell (information information_le measurable_local)

variable {α : Type} {u : Spin → α} {A D E : Set Site} {X Y : Reading}

private theorem nested_paste (ha : A ⊆ D) (σ τ η : Spin) :
    paste D (paste A (τ,σ),η) = paste A (τ,paste D (σ,η)) := by
  classical
  funext x
  by_cases hx : x ∈ A
  · simp [paste,keep,hx,ha hx]
  simp [paste,keep,hx]

private theorem exterior_paste {δ : Type*} {Z : Spin → δ}
    (hd : DependsOn Z Aᶜ) (σ τ : Spin) : Z (paste A (τ,σ)) = Z σ := by
  classical
  refine hd fun x h => ?_
  have hx : x ∉ A := h
  simp [paste,keep,hx]

theorem cell_exchange (ha : A ⊆ D) (hu : DependsOn u A) (he : E ⊆ Aᶜ)
    (hy : Valid Y) (hY : DependsOn Y Aᶜ) (hx : Valid X) :
    Patch.tilt D E Y (refreshCell A u X) = refreshCell A u (Patch.tilt D E Y X) := by
  funext σ
  let S := Variation.cell u (u σ)
  let f := fun η τ => Y (paste D (σ,η)) * X (paste A (τ,paste D (σ,η)))
  have hm : Measurable (Function.uncurry f) := by
    have hp := (paste_measurable D).comp
      (show Measurable (fun p : Spin × Spin => (σ,p.1)) from
        measurable_const.prodMk measurable_fst)
    exact (hy.1.comp hp).mul
      (hx.1.comp ((paste_measurable A).comp (measurable_snd.prodMk hp)))
  have hi : Integrable (Function.uncurry f) ((redraw E σ).prod (vacuum.restrict S)) := by
    refine .of_bound hm.aestronglyMeasurable 1 (.of_forall fun q => ?_)
    change ‖Y _ * X _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx.abs _)).trans (hy.abs _)
  have h₁ (η) : u (paste D (σ,η)) = u σ := (hu.mono ha) fun x h => keep_mem _ _ h
  have h₂ (τ) : redraw E (paste A (τ,σ)) = redraw E σ :=
    exterior_paste ((redraw_on E).mono he) σ τ
  have h₃ (τ) : average D E Y (paste A (τ,σ)) = average D E Y σ := by
    simp only [average,h₂,nested_paste ha,exterior_paste hY]
  have h₄ : average D E (fun τ => Y τ * refreshCell A u X τ) σ =
      (∫ η, (∫ τ in S, f η τ ∂vacuum) ∂redraw E σ) / vacuum.real S := by
    simp only [average,refreshCell_eq,h₁,f,S,integral_const_mul,← mul_div_assoc,integral_div]
  rw [Patch.tilt,h₄,integral_integral_swap hi,div_right_comm,refreshCell_eq]
  simp only [Patch.tilt,h₃]
  simp only [average,h₂,nested_paste ha,exterior_paste hY,integral_div]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
