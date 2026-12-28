module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
import Mathlib.MeasureTheory.Group.Integral

/-! Rotational averaging commutes with a conditional update in an
intermediate volume. In particular the value of the aligned zero
mode at an exterior is a prediction of one bounded local reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read updates_kernel)
open Angle

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {A C D S : Finset Site}

theorem channel_tower (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : S ⊆ D) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    (∫ τ, channel β μ S C τ y ∂(updateLaw β D σ).toMeasure) = channel β μ D C σ y := by
  have hc : Continuous fun τ => conditionalDensity β C τ y :=
    (continuous_conditionalDensity 2 C).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hi := hc.integrable_of_hasCompactSupport (μ := (updateLaw β D σ).toMeasure)
    (.of_compactSpace _)
  simp only [channel, LayerBridge.Exterior.ratio, integral_div, windowDensity_apply,
    ← (updates_kernel β h σ).integral hi]

theorem rotated_channel (hi : Invariant β μ C) (S : Finset Site) (z : Circle)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    channel β μ S C (turn z σ) y =
      channel β μ S C σ ((rotatePattern (XY.spinMul z) C).symm y) := by
  rw [turn_rotate, ← hi.channel_rotate S (XY.spinMul z) σ, Homeomorph.apply_symm_apply]

theorem ground_tower (hi : Invariant β μ C) (h : S ⊆ D)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    (∫ τ, ground β μ S C τ y ∂(updateLaw β D σ).toMeasure) = ground β μ D C σ y := by
  let f (τ : SpinConfiguration 2) (z : Circle) := channel β μ S C (turn z τ) y
  have hc : Continuous f.uncurry := (LayerBridge.Exterior.continuous_ratio β S C μ).comp
    ((continuous_turn.comp continuous_swap).prodMk continuous_const)
  simp_rw [ground_eq]
  change (∫ τ, ∫ z, f τ z ∂XY.uniform ∂(updateLaw β D σ).toMeasure) = _
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [f, rotated_channel hi, channel_tower β μ h]

theorem ground_turn (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) (u : Circle) :
    ground β μ D C (turn u σ) y = ground β μ D C σ y := by
  have he (z : Circle) : turn z (turn u σ) = turn (u * z) σ := by
    funext x
    simp only [turn, XY.point.apply_symm_apply, mul_assoc, mul_left_comm z]
  simp only [ground_eq, he]
  exact integral_mul_left_eq_self (fun z => channel β μ D C (turn z σ) y) u (μ := XY.uniform)

theorem ground_on_boundary (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ S) {σ τ : SpinConfiguration 2}
    (h : ∀ i ∈ neighborhood S \ S, σ i = τ i) (y : Pattern 2 C) :
    ground β μ S C σ y = ground β μ S C τ y := by
  rw [ground_eq, ground_eq]
  refine integral_congr_ae (ae_of_all _ fun z => channel_on_boundary β μ hc ?_ y)
  intro i hi
  simp only [turn, h i hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
