module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Definition
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Independent axis reflections preserve the product circle law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Uncolored (reflect)
variable {V : Type}

def turn (s t : Bool) (z : Circle) := if s then reflect t z else (-1 : Circle) * (reflect t z)⁻¹

theorem turn_re (s t : Bool) (z : Circle) :
    XY.re (turn s t z) = XY.re z * sign s := by
  cases s <;> cases t <;> simp [turn,reflect,XY.re,sign]

theorem turn_im (s t : Bool) (z : Circle) :
    XY.im (turn s t z) = XY.im z * sign t := by
  cases s <;> cases t <;> simp [turn,reflect,XY.im,sign]

theorem continuous_turn (s t : Bool) : Continuous (turn s t) := by
  have hr : Continuous (reflect t) := by
    cases t
    · exact continuous_inv
    exact continuous_id
  cases s
  · exact continuous_const.mul hr.inv
  exact hr

theorem turn_preserving (s t : Bool) : MeasurePreserving (turn s t) XY.uniform XY.uniform := by
  have hr : MeasurePreserving (reflect t) XY.uniform XY.uniform := by
    cases t
    · exact Measure.measurePreserving_inv _
    exact MeasurePreserving.id _
  cases s
  · exact (measurePreserving_mul_left XY.uniform (-1 : Circle)).comp
      ((Measure.measurePreserving_inv XY.uniform).comp hr)
  exact hr

variable (f g : V → V) (u v : V → Bool)

def flip (a : V → Circle) (j : V) := turn (u (f j)) (v (g j)) (a j)

theorem continuous_flip : Continuous (flip f g u v) :=
  continuous_pi fun j => (continuous_turn _ _).comp (continuous_apply j)

theorem flip_preserving [Fintype V] : MeasurePreserving (flip f g u v) (XY.product V) (XY.product V) :=
  measurePreserving_pi _ _ (f := fun j => turn (u (f j)) (v (g j))) fun _ =>
    turn_preserving _ _

theorem integral_flip [Fintype V] [DecidableEq V] {F : (V → Circle) → ℝ}
    (hF : Continuous F) :
    (∫ a, ∑ u, ∑ v, F (flip f g u v a) ∂XY.product V) =
      (Fintype.card (V → Bool) : ℝ)^2 * ∫ a, F a ∂XY.product V := by
  have he (u v) : (∫ a, F (flip f g u v a) ∂XY.product V) = ∫ a, F a ∂XY.product V := by
    have hp := flip_preserving f g u v
    rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]
  have hi (u v) : Integrable (fun a => F (flip f g u v a)) (XY.product V) :=
    (hF.comp (continuous_flip f g u v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
  simp only [integral_finsetSum _ (fun _ _ => hi _ _), he, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sq, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
