module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Ward
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Span
import Mathlib.Tactic

/-! The Ward identity in the common field variable t, expressed in the derivatives of the finite pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}

def drive (ρ m : ℝ) (r : ℕ) := ρ * r / m

theorem drive_pos (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r] :
    0 < drive ρ m r :=
  div_pos (mul_pos hρ (Nat.cast_pos.mpr (NeZero.pos r))) hm

theorem scale_card (L : ℕ+) (ρ m : ℝ) (r : ℕ) [NeZero r] :
    scaleField L ρ m * Fintype.card (Periodic.T (r * L.val) L) = drive ρ m r * L.val := by
  have hl := width_pos L
  rw [scaleField,card_period,drive]
  by_cases h : m = 0
  · simp [h]
  field_simp

theorem velocity_eq (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :
    velocity N L β ρ m r t = drive ρ m r * L.val * magnetic N L β ρ m r t := by
  rw [velocity, magnetic, ← scale_card]
  simp only [total_eq, integral_const_mul, mul_assoc]

theorem field_eq (L : ℕ+) (ρ m t : ℝ) : field L ρ m t = scaleField L ρ m * t := by
  rw [field, scaleField, div_mul_eq_mul_div]

theorem field_pos (L : ℕ+) (hρ : 0 < ρ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    0 < field L ρ m t := by
  have := width_pos L
  unfold field
  positivity

theorem radius_scaled (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r]
    {t : ℝ} (ht : 0 < t) :
    (drive ρ m r * L.val)^2 *
      (∫ σ, ‖PhaseDiagram.torusMean σ‖^2 ∂ensemble N L β ρ m r t) =
      velocity N L β ρ m r t ^ 2 + longitudinal N L β ρ m r t +
        2 * d N * (velocity N L β ρ m r t / t) := by
  let p := prismMap (r * L.val) L.val
  let ν := ensemble N L β ρ m r t
  have he : (Fintype.card (Periodic.T (r * L.val) L) : ℝ)^2 *
      (∫ σ, ‖PhaseDiagram.torusMean σ‖^2 ∂ν) =
      (∫ σ, total 0 σ ∂ν)^2 + variance (total 0) ν +
        ((N.val:ℝ) - 1) * ((∫ σ, total 0 σ ∂ν) / field L ρ m t) :=
    radius_identity β p 0 (field_pos L hρ hm ht)
  have hl := width_pos L
  have hs : 0 < scaleField L ρ m := by unfold scaleField; positivity
  rw [← scale_card, mul_pow, mul_assoc, he, field_eq, velocity, longitudinal, d]
  change _ = (scaleField L ρ m * (∫ σ, total 0 σ ∂ν))^2 + scaleField L ρ m ^ 2 *
    variance (total 0) ν + 2 * (((N.val:ℝ)-1)/2) * ((scaleField L ρ m * (∫ σ, total 0 σ ∂ν))/t)
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
