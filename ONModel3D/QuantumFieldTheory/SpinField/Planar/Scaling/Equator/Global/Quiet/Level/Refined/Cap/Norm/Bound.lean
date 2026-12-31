module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At radii above one half use the original mean-square norm.
At smaller radii the separation estimate supplies the entire
power. This gives one constant per generator on the whole path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical MeasureTheory Real Filter Set
open Cap.Scalar (Test Quadrant)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Cayley (curve original radial)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ : ℝ}

theorem coarse (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (X : Lp ℝ 2 Q.toMeasure) : Quarter.reflection X ≤ ‖X‖^2 := by
  rw [Prism.reflected hr]
  have hi := real_inner_le_norm X (Lp.compMeasurePreserving _ hr X)
  rwa [show ‖Lp.compMeasurePreserving _ hr X‖ = ‖X‖ from
    (Lp.compMeasurePreservingₗᵢ ℝ _ hr).norm_map X,← sq] at hi

theorem bound (d : Scalar.Law Q c Δ) (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : 0 < Δ) (a : Quadrant Q c) :
    ∃ D : ℝ, ∀ s ∈ Ioc (0:ℝ) 1,
      Quarter.reflection (reading d.unit (curve d a s).val.f) ≤ D*s^(2*Δ) := by
  let B := ‖reading d.unit (original d a).f‖^2 / (1/2:ℝ)^(2*Δ)
  let C := (1/2:ℝ)^(-2*Δ)*(mass (radial d (original d a))*mass (original d a))
  refine ⟨max B C,fun s hs => ?_⟩
  have ht := hs.1
  rcases le_total s (1/2) with he|he
  · rw [compared d a hr hs]
    exact (price d (Cayley.exterior d a) hΔ ⟨hs.1,he⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right B C) (by positivity))
  refine (coarse hr _).trans ?_
  rw [size d a hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left B C) (by positivity))
  have hB : 0 ≤ B := by unfold B; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow (by norm_num) he
    (by positivity : 0 ≤ 2*Δ)) hB)
  unfold B
  rw [div_mul_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
