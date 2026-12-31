module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Even
public import Mathlib.Topology.ContinuousMap.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Tactic.Linarith

/-! The spin sign removes the even part of the conditional density.
The first aligned harmonic then bounds the prediction of every odd
reading, uniformly in the exterior and in the number of its modes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet

open MeasureTheory PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Planar.Recovery.Layer.Match (inside continuous_inside wall wall_eq)
open Synchronous (Reading)
open Direction (Signed)
open Determinant (predict)

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {D A : Finset Site} {X : Reading} {b : Bool} {d : Fin 3}

private theorem scalar {g c v m t u : ℝ} (hg : 0 < g) (ht : 0 ≤ t)
    (hs : t ≤ 1/8) (hu : u ≤ t^2) (hm : |m| ≤ g*t)
    (hc : |c - g - 2*m| ≤ 4*g*u) (hv : |g - v| ≤ 4*g*u) :
    |c - v| ≤ 8*t*c := by
  have he : g*u ≤ g*t/8 := by
    have hh := mul_le_mul_of_nonneg_left hs ht
    rw [sq] at hu
    linarith only [mul_le_mul_of_nonneg_left (hu.trans hh) hg.le]
  have hl : g ≤ 2*c := by
    linarith only [(abs_le.mp hc).1, (abs_le.mp hm).1, he, mul_le_mul_of_nonneg_left hs hg.le, hg]
  have hk := mul_le_mul_of_nonneg_left hl ht
  apply abs_le.mpr
  constructor <;> linarith only [hk, he, (abs_le.mp hc).1, (abs_le.mp hc).2,
    (abs_le.mp hm).1, (abs_le.mp hm).2, (abs_le.mp hv).1, (abs_le.mp hv).2, mul_nonneg hg.le ht]

theorem channel_odd (hβ : 0 ≤ β) (h : A ⊆ D) (ht : harmonic β μ D A 1 ≤ 1/8)
    (σ : SpinConfiguration 2) (y : Pattern 2 A) :
    |channel β μ D A σ y - Angle.signAverage β μ D A σ y| ≤
      8 * harmonic β μ D A 1 * channel β μ D A σ y := by
  refine scalar (ground_pos ..) (Angle.harmonic_nonneg hβ μ h 1) ht (Angle.second_le hβ μ h)
    (Angle.real_le hβ μ h σ y 1) ?_ (Angle.signAverage_tail hβ μ h ht σ y)
  simpa only [turn_one, Circle.coe_one, mul_one, Angle.real_mode] using
    Angle.remainder hβ μ h ht σ y 1

private theorem wall_neg (hs : Signed b d X) (β : ℝ) (D : Finset Site)
    (σ : SpinConfiguration 2) : wall β D X (turn (-1) σ) = -wall β D X σ := by
  let O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  have he : turn (-1) σ = rotateConfig O σ := by
    funext x
    apply XY.point.injective
    rw [turn, XY.point.apply_symm_apply]
    apply Circle.ext
    rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_one, neg_one_mul]
    exact (map_neg XY.complexCoord (σ x).val).symm
  have hn (τ) := hs.spin τ (rotateConfig O τ) (fun _ => rfl)
  rw [he, wall, ← rotate_updateLaw, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig O).measurable.aemeasurable X.continuous.aestronglyMeasurable]
  simp only [hn, integral_neg, wall]

private theorem odd_integral (hμ : ResamplesWindow β A μ) (h : A ⊆ D)
    (hs : Signed b d X) (hx : DependsOn X (A : Set Site)) (σ : SpinConfiguration 2) :
    (∫ y, inside A X y * (channel β μ D A σ y - Angle.signAverage β μ D A σ y)
      ∂base μ A) = wall β D X σ := by
  have hi (τ) : Integrable (fun y => inside A X y * channel β μ D A τ y) (base μ A) :=
    ((continuous_inside _ X.continuous).mul (continuous_channel ..)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun y => inside A X y * Angle.signAverage β μ D A σ y) (base μ A) :=
    ((continuous_inside _ X.continuous).mul
      (continuous_curry σ (Angle.joint_signAverage β μ D A))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp only [mul_sub]
  rw [integral_sub (hi _) hj]
  simp only [Angle.signAverage, ← mul_div_assoc, mul_add]
  rw [integral_div,
    integral_add (hi _) (hi _), wall_eq hμ h X.continuous hx, wall_eq hμ h X.continuous hx,
    wall_neg hs, add_neg_cancel, zero_div, sub_zero]

theorem pointwise (hβ : 0 ≤ β) (hμ : ResamplesWindow β A μ) (h : A ⊆ D)
    (hs : Signed b d X) (hx : DependsOn X (A : Set Site)) (σ : SpinConfiguration 2) :
    |predict β D X σ| ≤ 8 * harmonic β μ D A 1 * predict β D |X| σ := by
  change |wall β D X σ| ≤ 8 * harmonic β μ D A 1 * wall β D (⇑|X|) σ
  rcases le_or_gt (harmonic β μ D A 1) (1/8) with ht|ht
  · have ha : DependsOn (⇑|X|) (A : Set Site) := fun _ _ he => congrArg abs (hx he)
    have hi : Integrable (fun y => inside A (⇑|X|) y * channel β μ D A σ y) (base μ A) :=
      ((continuous_inside _ (show Continuous (⇑|X|) from |X|.continuous)).mul
        (continuous_channel ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← odd_integral hμ h hs hx, ← wall_eq hμ h |X|.continuous ha, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul _) ?_)
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [abs_mul, mul_left_comm _ (inside _ _ _)]
    exact mul_le_mul_of_nonneg_left (channel_odd hβ h ht σ y) (abs_nonneg _)
  · have hu : |wall β D X σ| ≤ wall β D (⇑|X|) σ := abs_integral_le_integral_abs
    exact hu.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hu) (by linarith only [ht]))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet
