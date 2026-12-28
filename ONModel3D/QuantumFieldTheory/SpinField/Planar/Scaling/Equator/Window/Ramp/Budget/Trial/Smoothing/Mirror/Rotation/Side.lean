module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
import Mathlib.Tactic.Ring
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The even likelihood of an interior pattern as a function
of its common phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open LayerBridge.Surface
open LayerBridge.Exterior (updates_kernel)
open Stress.Fixed.Construction.WallGate (region mem_region region_disjoint induced sample
  continuous_sample sample_depends average_induced)
open NonGaussian (betaChi)
open Quarter (observe_depends)
open Relay

variable {S T D E Λ : Finset Site} {F : SpinConfiguration 2 → ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
open Affinity (spin)
open Relay.Angle

def leg (h : S ⊆ Λ) (D : Finset Site) (a : ↥Λ → Circle)
    (x : Circle) (σ : SpinConfiguration 2) : ℝ :=
  likelihood D S σ (table h (spin x a))

theorem continuous_leg (h : S ⊆ Λ) (D : Finset Site) (a : ↥Λ → Circle) (x : Circle) :
    Continuous (leg h D a x) :=
  continuous_curry (table h (spin x a)) ((continuous_likelihood D S).comp continuous_swap)

theorem table_spin (h : S ⊆ Λ) (a : ↥Λ → Circle) (x : Circle) :
    table h (spin x a) = rotatePattern (XY.spinMul x) S (table h a) := by
  funext i
  apply XY.point.injective
  change XY.point (XY.point.symm (x * a ⟨_,h i.property⟩)) =
    XY.point (rotateSpin (XY.spinMul x) (XY.point.symm (a ⟨_,h i.property⟩)))
  rw [XY.point_rotate, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem leg_turn (h : S ⊆ Λ) (D : Finset Site) (a : ↥Λ → Circle)
    (x : Circle) (σ : SpinConfiguration 2) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    leg h D a x σ =
      channel betaChi μ D S (turn x⁻¹ σ) (table h a) *
        windowDensity 2 S (betaChi, μ) (table h a) := by
  have he : rotateConfig (XY.spinMul x) (turn x⁻¹ σ) = σ := by
    rw [← turn_rotate]
    funext i
    simp [turn]
  have ht := window_rotate betaChi S (XY.spinMul x) (updateLaw betaChi D (turn x⁻¹ σ)) (table h a)
  rw [rotate_updateLaw, he, ← table_spin] at ht
  rw [channel, LayerBridge.Exterior.ratio, div_mul_cancel₀ _ (windowDensity_pos _ _ _).ne']
  exact ht

def side (h : S ⊆ Λ) (D : Finset Site) (a : ↥Λ → Circle)
    (x : Circle) (σ : SpinConfiguration 2) : ℝ :=
  (leg h D a x σ + leg h D a (-x) σ) / 2

theorem side_eq (h : S ⊆ Λ) (D : Finset Site) (a : ↥Λ → Circle)
    (x : Circle) (σ : SpinConfiguration 2) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    side h D a x σ =
      signAverage betaChi μ D S (turn x⁻¹ σ) (table h a) *
        windowDensity 2 S (betaChi, μ) (table h a) := by
  have he : turn (-x)⁻¹ σ = turn (-1) (turn x⁻¹ σ) := by
    funext i
    simp [turn]
  rw [side, leg_turn _ _ _ _ _ μ, leg_turn _ _ _ _ _ μ, he, ← add_mul,
    signAverage, div_mul_eq_mul_div]

theorem side_oscillates (h : S ⊆ Λ) (hs : S ⊆ D) (a : ↥Λ → Circle)
    (ht : harmonic betaChi μ D S 1 ≤ 1/8) :
    Oscillates (side h D a) (harmonic betaChi μ D S 2) := by
  refine ⟨fun x => ((continuous_leg _ _ _ _).add (continuous_leg _ _ _ _)).div_const _,
    fun x σ => ?_, fun x y σ => ?_⟩
  · rw [side_eq _ _ _ _ _ μ]
    exact (mul_pos (signAverage_pos _ _ _ _ _ _) (windowDensity_pos _ _ _)).le
  · rw [side_eq _ _ _ _ _ μ, side_eq _ _ _ _ _ μ, ← sub_mul, abs_mul,
      abs_of_pos (windowDensity_pos _ _ _)]
    refine (mul_le_mul_of_nonneg_right
      (turn_bound NonGaussian.Threshold.betaChi_pos.le μ hs ht σ (table h a) x⁻¹ y⁻¹)
      (windowDensity_pos _ _ _).le).trans_eq ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
