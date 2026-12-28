module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Loss
import Mathlib.Tactic.Linarith

/-! Projection of the full conditional density and its first harmonic
onto arbitrary subwindows of the same inner cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior Finset

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A C : Finset Site}
    {v : Fin 2 → ℝ} {B : ℝ}

def model (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (v : Fin 2 → ℝ) (x : Pattern 2 A) : ℝ :=
  1 + ∑ i, wire β ν D A x i * v i

theorem continuous_model (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D A : Finset Site) (v : Fin 2 → ℝ) : Continuous (model β ν D A v) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    (continuous_wire β ν D A i).mul continuous_const)

theorem model_bound (hw : ∀ x i, |wire β ν D A x i| ≤ B) (hv : ∀ i, |v i| ≤ 1)
    (x : Pattern 2 A) : |model β ν D A v x - 1| ≤ 2 * B := by
  have h (i : Fin 2) : |wire β ν D A x i * v i| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans (hw x i)
  rw [model, add_sub_cancel_left, Fin.sum_univ_two, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h 0) (h 1))

theorem model_pos (hw : ∀ x i, |wire β ν D A x i| ≤ B) (hv : ∀ i, |v i| ≤ 1)
    (hb : 2 * B < 1) (x : Pattern 2 A) : 0 < model β ν D A v x := by
  linarith [(abs_le.mp (model_bound hw hv x)).1]

theorem model_integral (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D A : Finset Site) (v : Fin 2 → ℝ) {F : Pattern 2 A → ℝ} (hF : Continuous F) :
    (∫ x, F x * model β ν D A v x ∂base ν A) = (∫ x, F x ∂base ν A) +
      ∑ i, (∫ x, F x * wire β ν D A x i ∂base ν A) * v i := by
  have hi (i : Fin 2) : Integrable (fun x => F x * wire β ν D A x i * v i) (base ν A) :=
    ((hF.mul (continuous_wire β ν D A i)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [model, mul_add, mul_one, mul_sum, ← mul_assoc]
  rw [integral_add (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ fun i _ => hi i]
  simp_rw [integral_mul_const]

theorem model_mass (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (v : Fin 2 → ℝ) :
    (∫ x, model β ν D A v x ∂base ν A) = 1 := by
  simpa [wire_zero hν hA] using
    model_integral β ν D A v (continuous_const (y := (1 : ℝ)))

/-- Exact projection of the wired coefficient, before any approximation. -/
theorem wire_project (hν : LayerBridge.Surface.InRegion β D ν) (h : A ⊆ C) (hC : C ⊆ D)
    {F : Pattern 2 A → ℝ} (hF : Continuous F) (i : Fin 2) :
    (∫ x, F x * wire β ν D A x i ∂base ν A) =
      ∫ x, F (restrict₂ (π := fun _ => Spin 2) h x) * wire β ν D C x i ∂base ν C := by
  have hc : Continuous fun x : Pattern 2 C => F (restrict₂ (π := fun _ => Spin 2) h x) :=
    hF.comp (continuous_restrict₂ (A := fun _ => Spin 2) h)
  rw [integral_wire (hν _ (h.trans hC)).window (h.trans hC) hF,
    integral_wire (hν _ hC).window hC hc]
  rfl

theorem model_project (hν : LayerBridge.Surface.InRegion β D ν) (h : A ⊆ C) (hC : C ⊆ D)
    (v : Fin 2 → ℝ) {F : Pattern 2 A → ℝ} (hF : Continuous F) :
    (∫ x, F x * model β ν D A v x ∂base ν A) =
      ∫ x, F (restrict₂ (π := fun _ => Spin 2) h x) * model β ν D C v x ∂base ν C := by
  have hc : Continuous fun x : Pattern 2 C => F (restrict₂ (π := fun _ => Spin 2) h x) :=
    hF.comp (continuous_restrict₂ (A := fun _ => Spin 2) h)
  rw [model_integral _ _ _ _ _ hF, model_integral _ _ _ _ _ hc]
  simp_rw [wire_project hν h hC hF]
  congr 1
  exact (integral_map (continuous_read _).measurable.aemeasurable hF.aestronglyMeasurable).trans
    (integral_map (continuous_read _).measurable.aemeasurable hc.aestronglyMeasurable).symm

/-- A single outer vector predicts every inner report with the full-window
loss as a simultaneous bound. The inner set may be a wall. -/
theorem window_loss (hν : LayerBridge.Surface.InRegion β D ν) (h : A ⊆ C) (hC : C ⊆ D)
    (σ : SpinConfiguration 2) (ha : ∀ x, 0 < model β ν D A v x)
    (hc : ∀ x, 0 ≤ model β ν D C v x) :
    loss (base ν A) (channel β ν D A σ) (model β ν D A v) ≤
      loss (base ν C) (channel β ν D C σ) (model β ν D C v) := by
  refine loss_project (continuous_restrict₂ (A := fun _ => Spin 2) h)
    (continuous_channel _ _ _ _ _) (continuous_model _ _ _ _ _)
    (fun x => (channel_pos _ _ _ _ _ x).le) hc (continuous_channel _ _ _ _ _)
    (continuous_model _ _ _ _ _) (channel_pos _ _ _ _ _) ha ?_
    (fun _ hF => model_project hν h hC v hF)
  intro F hF
  have hp : Continuous fun x : Pattern 2 C => F (restrict₂ (π := fun _ => Spin 2) h x) :=
    hF.comp (continuous_restrict₂ (A := fun _ => Spin 2) h)
  rw [integral_channel (hν _ (h.trans hC)).window (h.trans hC) σ hF,
    integral_channel (hν _ hC).window hC σ hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
