module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! A one-sided conditional operator tilted by a nonnegative
insertion. It vanishes when the normalizing integral is zero. All
identities below hold pointwise, including on that set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {X Y Z : Reading} {A B D E J : Set Site}

def tilt (A J : Set Site) (Y X : Reading) : Reading :=
  fun σ => average A J (fun τ => Y τ * X τ) σ / average A J Y σ

private theorem average_mul_le (A J : Set Site) (hy : Valid Y) (hx : Valid X) (σ : Spin) :
    average A J (fun τ => Y τ * X τ) σ ≤ average A J Y σ := by
  have h (Z : Reading) (hz : Valid Z) : Integrable (fun τ => Z (paste A (σ,τ))) (redraw J σ) :=
    .of_bound (hz.1.comp ((paste_measurable A).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
        (.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hz.abs _)
  exact integral_mono (h _ (hy.mul hx)) (h _ hy) fun τ =>
    mul_le_of_le_one_right (hy.2 _).1 (hx.2 _).2

theorem tilt_valid (A J : Set Site) (hy : Valid Y) (hx : Valid X) :
    Valid (tilt A J Y X) := by
  have h₁ := average_valid A J (hy.mul hx)
  have h₂ := average_valid A J hy
  refine ⟨h₁.1.div h₂.1,fun σ => ⟨div_nonneg (h₁.2 σ).1 (h₂.2 σ).1,?_⟩⟩
  exact div_le_one_of_le₀ (average_mul_le A J hy hx σ) (h₂.2 σ).1

theorem tilt_cancel (A J : Set Site) (hy : Valid Y) (hx : Valid X) (σ : Spin) :
    tilt A J Y X σ * average A J Y σ = average A J (fun τ => Y τ * X τ) σ := by
  unfold tilt
  by_cases h : average A J Y σ = 0
  · rw [h,mul_zero]
    exact le_antisymm (((average_valid A J (hy.mul hx)).2 σ).1)
      ((average_mul_le A J hy hx σ).trans_eq h)
  exact div_mul_cancel₀ _ h

theorem tilt_scope (hY : DependsOn Y B) (hX : DependsOn X E)
    (hAB : A ∩ B ⊆ D) (hj : J ⊆ D) :
    DependsOn (tilt A J Y X) ((E ∩ A) ∪ D) := by
  have h₁ : DependsOn (fun σ => Y σ * X σ) (B ∪ E) :=
    fun _ _ he => congrArg₂ (· * ·) ((hY.mono Set.subset_union_left) he)
      ((hX.mono Set.subset_union_right) he)
  have h₂ : ((B ∪ E) ∩ A) ∪ J ⊆ (E ∩ A) ∪ D := by
    rintro x (⟨hb|he,ha⟩|hj')
    · exact .inr (hAB ⟨ha,hb⟩)
    · exact .inl ⟨he,ha⟩
    exact .inr (hj hj')
  have h₃ : (B ∩ A) ∪ J ⊆ (E ∩ A) ∪ D := by
    rintro x (⟨hb,ha⟩|hj')
    · exact .inr (hAB ⟨ha,hb⟩)
    exact .inr (hj hj')
  exact fun _ _ he => congrArg₂ (· / ·) ((average_scope A J h₁).mono h₂ he)
    ((average_scope A J hY).mono h₃ he)

theorem tilt_plain (A J : Set Site) (X : Reading) :
    tilt A J 1 X = average A J X := by
  funext σ
  simp [tilt,average]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
