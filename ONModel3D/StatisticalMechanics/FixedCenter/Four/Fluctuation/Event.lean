module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Estimate

/-! Event forms of the one-edge comparisons, for radial block events
and for arbitrary events on a single complex trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Four.Stream Window

private theorem indicator_mem {X : Type} (A : Set X) (x : X) :
    A.indicator (1 : X → ℝ) x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : x ∈ A <;> simp [h]

private theorem indicator_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {A : Set Y} (hA : MeasurableSet A) {f : X → Y} (hf : Measurable f) :
    (∫ x, A.indicator (1 : Y → ℝ) (f x) ∂μ) = μ.real {x | f x ∈ A} := by
  have he : (fun x => A.indicator (1 : Y → ℝ) (f x)) = (f ⁻¹' A).indicator 1 := by
    funext x
    by_cases h : f x ∈ A <;> simp [h]
  rw [he, integral_indicator_one (hf hA)]
  rfl

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}
  {m : ℕ} {Δ : ℝ} {e : E}

theorem radial_event (h : Radial.Control G t m Δ e) (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    {A : Set (Sample m)} (hA : MeasurableSet A)
    (hr : ∀ x y, Radial.Equal x y → (x ∈ A ↔ y ∈ A)) :
    (Tilted.law G t m Δ).real {ω | read e (G.path Δ ω) ∈ A} ≤
      √(Buffer.constant G.β) * √((law G.β m Δ).real A) := by
  have hv : Radial.Test (A.indicator (1 : Sample m → ℝ)) := by
    intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx,(hr x y hxy).mp hx]
    simp [hx,mt (hr x y hxy).mpr hx]
  have hm : Measurable (fun ω : World N V E m => read e (G.path Δ ω)) :=
    (Window.continuous_read e m).measurable.comp (Convert.continuous_path G m Δ).measurable
  have hl := radial h hs (measurable_one.indicator hA) (indicator_mem A) hv
  rw [indicator_integral _ hA hm, integral_indicator_one hA] at hl
  exact hl

theorem path_event (h : Radial.Control G t m Δ e) (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    {A : Set (Fin m → ℂ)} (hA : MeasurableSet A) (i : Arm) :
    (Tilted.law G t m Δ).real {ω | (G.path Δ ω).2 ((e,i.1),i.2) ∈ A} ≤
      √(Buffer.constant G.β) * √((law G.β m Δ).real {x | x.2 i ∈ A}) := by
  have hm : Measurable (fun ω : World N V E m => (G.path Δ ω).2 ((e,i.1),i.2)) :=
    (measurable_pi_apply _).comp (Convert.continuous_path G m Δ).measurable.snd
  have hl := estimate h hs (measurable_one.indicator hA) (indicator_mem A) i
  rw [indicator_integral _ hA hm, indicator_integral _ hA (Buffer.arm_preserving G.β m Δ i).measurable] at hl
  exact hl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
