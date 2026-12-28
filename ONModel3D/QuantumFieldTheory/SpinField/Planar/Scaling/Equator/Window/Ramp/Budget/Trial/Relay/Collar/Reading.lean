module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Tower
import Mathlib.Tactic.Linarith

/-! Read the intermediate wired density on a true spin window. It
has mass one, is invariant under every common rotation and lies
between zero and two once that collar has small first harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read updates_kernel)
open Angle

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {A C D S : Finset Site}
open LayerBridge.Surface

/-- The intermediate outer density after the core has been wired. -/
def density (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (S C A : Finset Site) (y : Pattern 2 A) :=
  ground β μ S C (fillRegion A XY.aligned y) (aligned C)

theorem continuous_density (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (S C A : Finset Site) : Continuous (density β μ S C A) :=
  (continuous_curry (aligned C) ((joint_ground β μ S C).comp continuous_swap)).comp
    (continuous_fill A XY.aligned)

theorem at_read (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) (σ : SpinConfiguration 2) :
    density β μ S C A (read A σ) = ground β μ S C σ (aligned C) := by
  apply ground_on_boundary β μ hc
  intro i hi
  simp [fillRegion, LayerBridge.Exterior.read, ha hi]

theorem at_turn (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) (σ : SpinConfiguration 2) (z : Circle) :
    density β μ S C A (read A (turn z σ)) = density β μ S C A (read A σ) := by
  rw [at_read β μ hc ha, at_read β μ hc ha, ground_turn]

theorem mass (hi : Invariant β μ C) (hu : Updates β S μ)
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) :
    (∫ y, density β μ S C A y ∂base μ A) = 1 := by
  rw [base, integral_map (LayerBridge.Exterior.continuous_read _).measurable.aemeasurable
    (continuous_density _ _ _ _ _).aestronglyMeasurable]
  simp only [at_read β μ hc ha, hi.ground_average hu]

theorem density_bounds (hβ : 0 ≤ β) (hi : Invariant β μ C)
    (hr : ResamplesWindow β C μ) (hc : C ⊆ S)
    (ht : 0 < harmonic β μ S C 1) (hs : harmonic β μ S C 1 ≤ 1 / 8)
    (hq : channel β μ S C (turn LayerBridge.Twist.quarter XY.aligned) (aligned C) ≤ 1)
    (y : Pattern 2 A) :
    0 < density β μ S C A y ∧ density β μ S C A y ≤ 2 :=
  ⟨ground_pos _ _ _ _ _ _, ((div_le_one (peak_pos β μ S C)).mp
    (fraction_le_one hβ hi hr hc ht (fillRegion A XY.aligned y))).trans (peak_upper hβ μ hc hs hq).1⟩

theorem conditional (hi : Invariant β μ C) (hr : ResamplesWindow β A μ)
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) (hs : S ⊆ D) (hd : A ⊆ D)
    (σ : SpinConfiguration 2) :
    (∫ y, density β μ S C A y * channel β μ D A σ y ∂base μ A) =
      ground β μ D C σ (aligned C) := by
  rw [integral_channel hr hd σ (continuous_density _ _ _ _ _)]
  simp only [at_read β μ hc ha, ground_tower hi hs]

theorem prediction (hi : Invariant β μ C) (hr : ResamplesWindow β A μ)
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) (hs : S ⊆ D) (hd : A ⊆ D)
    (σ : SpinConfiguration 2) :
    (∫ y, density β μ S C A y * signAverage β μ D A σ y ∂base μ A) =
      ground β μ D C σ (aligned C) := by
  have ht (τ) : Integrable (fun y => density β μ S C A y * channel β μ D A τ y) (base μ A) :=
    ((continuous_density _ _ _ _ _).mul (continuous_channel _ _ _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [signAverage, ← mul_div_assoc, mul_add, integral_div, integral_add (ht _) (ht _),
    conditional hi hr hc ha hs hd, ground_turn]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
