module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import Mathlib.Tactic.Linarith

/-! The two-coordinate trial responds to the same outer vector as the
true inner window. Centering holds for either free reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {F A D : Finset Site}
    {a : ℝ}

def Centered (μ : ProbabilityMeasure (SpinConfiguration 2)) (F : Finset Site) (a : ℝ) : Prop :=
  ∀ i, (∫ σ, clipped (reading F a σ) i ∂μ.toMeasure) = 0

private def reversal : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ

private theorem reversed (F : Finset Site) (a : ℝ) (i : Fin 2) (σ : SpinConfiguration 2) :
    clipped (reading F a (rotateConfig reversal σ)) i = -clipped (reading F a σ) i := by
  rw [← cropped_apply, ← cropped_apply, covariant_cropped F a reversal]
  rfl

theorem Centered.full (hμ : IsFreeBoundaryState β μ) (F : Finset Site) (a : ℝ) :
    Centered μ F a := by
  intro i
  let h (ν : ProbabilityMeasure (SpinConfiguration 2)) :=
    ∫ σ, clipped (reading F a σ) i ∂ν.toMeasure
  have he : h (rotateLaw reversal μ) = h μ := congrArg h (rotate_free reversal hμ)
  unfold h rotateLaw at he
  erw [ProbabilityMeasure.toMeasure_map, integral_map
    (rotateConfig reversal).measurable.aemeasurable
    ((continuous_clipped i).comp (continuous_reading F a)).aestronglyMeasurable] at he
  simp only [Function.comp_apply, reversed, integral_neg] at he
  linarith

theorem Centered.local_free (β : ℝ) (h : F ⊆ A) (a : ℝ) :
    Centered (XY.freeLaw β A) F a := by
  intro i
  let f : C(SpinConfiguration 2, ℝ) :=
    ⟨_,(continuous_clipped i).comp (continuous_reading F a)⟩
  let g (x : Pattern 2 A) := f (fillRegion A XY.aligned x)
  have h0 : reversal ∘ (0 : Site → SpinSpace 2) = 0 := by
    funext x
    exact reversal.map_zero
  have e (x : Pattern 2 A) : g (rotatePattern reversal A x) = -g x := by
    refine Eq.trans ?_ (reversed F a i (fillRegion A XY.aligned x))
    change clipped (reading F a (fillRegion A XY.aligned (rotatePattern reversal A x))) i = _
    congr 1
    apply reading_congr
    intro y hy
    rw [← rotate_fill]
    simp [fillRegion, h hy]
  have he := rotate_expectation reversal β A 0 g
  rw [h0] at he
  have hz : finiteExpectation β A 0 g = 0 := by
    simp only [e, finiteExpectation, neg_mul, integral_neg, neg_div] at he
    unfold finiteExpectation
    linarith
  change (∫ σ, f σ ∂(volumeLaw β A 0 XY.aligned).toMeasure) = 0
  rw [integral_volumeLaw]
  exact hz

/-- Mean of a trial at a specified outer configuration, before conditioning
on any previously stopped windows. -/
def bare (β : ℝ) (D F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (i : Fin 2) : ℝ :=
  ∫ τ, clipped (reading F a τ) i ∂(updateLaw β D σ).toMeasure

theorem continuous_bare (β : ℝ) (D F : Finset Site) (a : ℝ) (i : Fin 2) :
    Continuous fun σ => bare β D F a σ i :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,(continuous_clipped i).comp (continuous_reading F a)⟩ :
      C(SpinConfiguration 2, ℝ))).comp (continuous_updateLaw 2 β D)

theorem bare_bound (β : ℝ) (D F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (i : Fin 2) :
    |bare β D F a σ i| ≤ 1 / 4 := by
  rw [bare, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1 / 4) ?_).trans_eq (by simp)
  exact ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (abs_clipped _ _)

private def test (A F : Finset Site) (a : ℝ) (i : Fin 2) (x : Pattern 2 A) :=
  clipped (reading F a (fillRegion A XY.aligned x)) i

private theorem continuous_test (A F : Finset Site) (a : ℝ) (i : Fin 2) :
    Continuous (test A F a i) :=
  ((continuous_clipped i).comp (continuous_reading F a)).comp (continuous_fill A XY.aligned)

private theorem test_read (hF : F ⊆ A) (a : ℝ) (i : Fin 2) (σ : SpinConfiguration 2) :
    test A F a i (read A σ) = clipped (reading F a σ) i := by
  rw [test, reading_congr (τ := σ) (fun x hx => by
    simp [fillRegion, hF hx, LayerBridge.Exterior.read])]

private theorem model_test (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hF : F ⊆ A) (hz : Centered μ F a) (v : Fin 2 → ℝ) (i : Fin 2) :
    (∫ x, test A F a i x * model β μ D A v x ∂base μ A) = coefficient β D F a * v i := by
  have hc := continuous_test A F a i
  have hu : (∫ x, test A F a i x ∂base μ A) = 0 := by
    rw [base, integral_map (continuous_read _).measurable.aemeasurable hc.aestronglyMeasurable]
    simp only [test_read hF]
    exact hz i
  have he (j : Fin 2) : (∫ x, test A F a i x * wire β μ D A x j ∂base μ A) =
      if j = i then coefficient β D F a else 0 := by
    unfold base
    erw [integral_map (continuous_read _).measurable.aemeasurable
      (hc.mul (continuous_wire β μ D A j)).aestronglyMeasurable]
    simp only [Pi.mul_apply, test_read hF]
    exact clipped_matrix hμ hA hF a j i
  rw [model_integral _ _ _ _ _ hc, hu]
  simp [he, ite_mul]

/-- The full window loss controls both trial coordinates. -/
theorem bare_error (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hF : F ⊆ A) (hz : Centered μ F a) {v : Fin 2 → ℝ}
    (hp : ∀ x, 0 ≤ model β μ D A v x) (σ : SpinConfiguration 2) (i : Fin 2) :
    |bare β D F a σ i - coefficient β D F a * v i| ≤
      Real.sqrt (loss (base μ A) (channel β μ D A σ) (model β μ D A v)) / 2 := by
  have hf := continuous_test A F a i
  have h := loss_test (continuous_channel _ _ _ _ _) (continuous_model _ _ _ _ _)
    (fun x => (channel_pos _ _ _ _ _ x).le) hp (channel_mass hμ hA σ)
    (model_mass hμ hA v) hf (fun x => abs_clipped _ _)
  rw [model_test hμ hA hF hz, integral_channel hμ hA σ hf] at h
  simp only [test_read hF] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
