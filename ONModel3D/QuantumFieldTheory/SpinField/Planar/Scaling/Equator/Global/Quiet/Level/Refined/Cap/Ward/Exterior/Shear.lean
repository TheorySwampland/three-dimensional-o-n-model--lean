module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The angular and translation terms of an axial spin-two insertion
on exterior words, including the time-column conservation equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open Critical Filter
open Equator.Rigid (normalizedKernel)
open QFTInfra.Foundation (Point Config radius)
open Planar.Recovery.Plane.Footprint (planeLift)
open Stress.Insertion.Radial (Good Primary Eigen Lowest K₀ Word raw lin_raw)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x w : Config 2 n}
    (T : Component Q Δ) (l : Fin n → Fin 2)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "H" => value T.vector l

theorem first (hx : Good (image x)) :
    twistDerivative H x 0 1 = value T.first.val l x :=
  derivative_angular T.system.geometry.conformal T.system.geometry.bounded T.element l hx
    (by decide : (0:Fin 3) ≠ 1)

theorem second (hx : Good (image x)) :
    twistDerivative H x 0 2 = value T.second.val l x :=
  derivative_angular T.system.geometry.conformal T.system.geometry.bounded T.element l hx
    (by decide : (0:Fin 3) ≠ 2)

theorem transverse (hx : Good (image x)) : twistDerivative H x 1 2 = 0 := by
  let A := Stress.Insertion.Radial.angles T.system.geometry.conformal T.system.geometry.bounded 3
  have he : twistDerivative H x 1 2 = value (A.Z T.element).val l x :=
    derivative_angular T.system.geometry.conformal T.system.geometry.bounded T.element l hx
      (by decide : (1:Fin 3) ≠ 2)
  have hz : A.Z T.element = 0 := T.still
  rw [he,hz,Submodule.coe_zero,value,inner_zero_left,mul_zero]

theorem divergence (hT : T.Shear) (hx : Good (image x)) :
    2 * translationDerivative H x 0 +
      translationDerivative (value T.first.val l) x 1 +
      translationDerivative (value T.second.val l) x 2 = 0 := by
  have he := T.divergence hT (raw (hx.word l))
  simp only [K₀,lin_raw,Word.K,Good.word] at he
  rw [translation_read T.system.geometry.conformal _ _ hx,
    translation_read T.system.geometry.conformal _ _ hx,
    translation_read T.system.geometry.conformal _ _ hx]
  rw [mul_left_comm (2:ℝ),← mul_add,← mul_add,he,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
