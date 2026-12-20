module

public import ONModel3D.StatisticalMechanics.Prism.Reference

/-! The finite free law and its adjacent-layer readings against the
independent reference, as in ising-ii/prism/bridge.md, lines 3–8 and 21–30. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory

variable {N : ℕ+} {ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem freeWeight_fill (β : ℝ) (D : Finset Site) (τ : SpinConfiguration N) (η : Pattern N D) :
    freeWeight β D (fillRegion D τ η) = weight β D 0 η := by
  apply congrArg (weight β D 0)
  funext i
  simp [fillRegion]

theorem integral_freeWeight (hρ : IsGibbsState 0 ρ) (β : ℝ) (D : Finset Site) :
    (∫ σ, freeWeight β D σ ∂ρ.toMeasure) = ∫ η, weight β D 0 η ∂reference N D := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ρ.toMeasure
  let W : C(SpinConfiguration N, ℝ) := ⟨freeWeight β D, continuous_freeWeight β D⟩
  exact (integral_reference hρ D W (depends_freeWeight β D) τ).trans
    (integral_congr_ae (ae_of_all _ (freeWeight_fill β D τ)))

theorem integral_volume_of_reference (hρ : IsGibbsState 0 ρ) (β : ℝ) (D : Finset Site)
    (τ : SpinConfiguration N) (F : C(SpinConfiguration N, ℝ))
    (hd : DependsOn (⇑F) (D : Set Site)) :
    (∫ σ, F σ ∂(volumeLaw β D 0 τ).toMeasure) =
      (∫ σ, F σ * freeWeight β D σ ∂ρ.toMeasure) / (∫ σ, freeWeight β D σ ∂ρ.toMeasure) := by
  let W : C(SpinConfiguration N, ℝ) := ⟨freeWeight β D, continuous_freeWeight β D⟩
  have hFW : DependsOn (⇑(F * W)) (D : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hd h) (depends_freeWeight β D h)
  have he := integral_reference hρ D (F * W) hFW τ
  simp only [W, ContinuousMap.mul_apply, ContinuousMap.coe_mk, freeWeight_fill] at he
  rw [integral_volumeLaw, integral_freeWeight hρ, he]
  rfl

theorem depends_column_pair (k : Fin 3) (B : Finset Site) (t : ℤ) (m n : ℕ)
    (F : C(Pattern N B × Pattern N B, ℝ)) :
    DependsOn (fun σ => F (rowAt k B (t + m) σ, rowAt k B (t + m + 1) σ))
      (column k B t (m + 1 + n) : Set Site) := by
  have hl : level k B (t + m) ⊆ column k B t (m + 1 + n) :=
    level_subset_column k B t (by omega)
  have hr : level k B (t + m + 1) ⊆ column k B t (m + 1 + n) := by
    rw [add_assoc, ← Nat.cast_succ]
    exact level_subset_column k B t (by omega)
  intro σ τ h
  exact congrArg F (Prod.ext
    ((depends_rowAt k B (t + m)).mono (Finset.coe_subset.mpr hl) h)
    ((depends_rowAt k B (t + m + 1)).mono (Finset.coe_subset.mpr hr) h))

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
