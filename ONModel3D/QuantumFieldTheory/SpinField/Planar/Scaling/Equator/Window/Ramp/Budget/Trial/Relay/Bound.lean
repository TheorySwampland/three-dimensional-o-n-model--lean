module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Projection
import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.Tactic.Linarith

/-! Pointwise control after restricting a wired cube. The original
window marginal has full support by the resampling identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface Finset

variable {β B : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {A C D : Finset Site}

private theorem base_positive (hμ : ResamplesWindow β A μ)
    {f : Pattern 2 A → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {x : Pattern 2 A} (hx : 0 < f x) : 0 < ∫ y, f y ∂base μ A := by
  rw [base, integral_map (continuous_read _).measurable.aemeasurable hf.aestronglyMeasurable]
  change 0 < ∫ σ, observe (⟨_,hf⟩ : C(Pattern 2 A, ℝ)) σ ∂μ.toMeasure
  rw [integral_windowDensity hμ]
  have hc : Continuous fun y => f y * windowDensity 2 A (β,μ) y :=
    hf.mul (windowDensity 2 A (β,μ)).continuous
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun y => mul_nonneg (hp y) (windowDensity_nonneg _ _ _))
    (mul_pos hx (windowDensity_pos _ _ _)).ne'

private theorem wire_le (hμ : InRegion β D μ) (h : A ⊆ C) (hC : C ⊆ D)
    {i : Fin 2} {d : ℝ} (hw : ∀ x, d * wire β μ D C x i ≤ B) (x : Pattern 2 A) :
    d * wire β μ D A x i ≤ B := by
  let u := fun y => d * wire β μ D A y i - B
  let f := fun y => max (u y) 0
  let p := restrict₂ (π := fun _ => Spin 2) h
  have hu : Continuous u := (continuous_const.mul (continuous_wire β μ D A i)).sub continuous_const
  have hf : Continuous f := hu.max continuous_const
  have hp : Continuous p := continuous_restrict₂ h
  have hfp : Continuous fun y => f (p y) := hf.comp hp
  have he : (∫ y, f y ∂base μ A) = ∫ y, f (p y) ∂base μ C := by
    exact (integral_map (continuous_read _).measurable.aemeasurable hf.aestronglyMeasurable).trans
      (integral_map (continuous_read _).measurable.aemeasurable hfp.aestronglyMeasurable).symm
  have h₁ : (∫ y, f y * u y ∂base μ A) ≤ 0 := by
    have hi : Integrable (fun y => f y * d * wire β μ D A y i) (base μ A) :=
      ((hf.mul continuous_const).mul (continuous_wire _ _ _ _ _)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hj : Integrable (fun y => f y * B) (base μ A) :=
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
    simp only [u, mul_sub, ← mul_assoc]
    rw [integral_sub hi hj, sub_nonpos, integral_mul_const, he]
    have hz : Continuous fun y => f y * d := hf.mul continuous_const
    rw [wire_project hμ h hC hz, ← integral_mul_const]
    exact integral_mono
      (((hfp.mul continuous_const).mul (continuous_wire _ _ _ _ _)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((hfp.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _) fun y => by
        change f (p y) * d * wire β μ D C y i ≤ f (p y) * B
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hw y) (le_max_right _ _)
  by_contra! hx
  have hx' : 0 < u x := sub_pos.mpr hx
  refine (not_lt_of_ge h₁) (base_positive (hμ _ (h.trans hC)).window
    (f := fun y => f y * u y) (hf.mul hu) ?_ (x := x)
    (mul_pos (hx'.trans_le (le_max_left _ _)) hx'))
  intro y
  rcases le_total (u y) 0 with hy | hy
  · rw [show f y = 0 from max_eq_right hy, zero_mul]
  · exact mul_nonneg (le_max_right _ _) hy

/-- The bound on a cube passes pointwise to its wall or to any smaller
readout, with no multiplicative loss. -/
theorem wire_bound (hμ : InRegion β D μ) (h : A ⊆ C) (hC : C ⊆ D)
    (hw : ∀ x i, |wire β μ D C x i| ≤ B) (x : Pattern 2 A) (i : Fin 2) :
    |wire β μ D A x i| ≤ B := by
  have hp := wire_le hμ h hC (i := i) (d := 1) (B := B)
    (fun y => by rw [one_mul]; exact (abs_le.mp (hw y i)).2) x
  have hn := wire_le hμ h hC (i := i) (d := -1) (B := B)
    (fun y => by rw [neg_one_mul]; linarith only [(abs_le.mp (hw y i)).1]) x
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
