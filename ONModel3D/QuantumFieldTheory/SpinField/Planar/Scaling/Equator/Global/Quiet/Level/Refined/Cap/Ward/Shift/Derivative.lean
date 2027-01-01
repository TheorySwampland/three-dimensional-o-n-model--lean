module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Special
import Mathlib.Tactic.Ring

/-! Differentiate the translated word reading at a fixed location.
The small sphere realizing the insertion is unchanged throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Planar.Recovery.Plane.Footprint (planeLift)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {w : Config 2 n} {r R : Spacing}
    (T : Component Q Δ) (l : Fin n → Fin 2) (z : ℂ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
open Stress.Insertion.Radial.Compressed (inverseShift act)
open Ward.Exterior (image diagonal twice)
variable {y : ℂ}
open Stress.Insertion.Radial (through P K special specialCoefficient translation)
open Ward.Exterior (action translationDerivative derivative_special derivative_translation)

theorem slope (hy : r.val + ‖y‖ ≤ R.val)
    (hw : Good (image w))
    (hx : Good (image (w - diagonal n (R.val⁻¹ • planeLift y))))
    (u : Config 2 n) :
    fderiv ℝ (Exterior.value (point T z r R y) l) w u =
      -((R.val^3)⁻¹) * fderiv ℝ (Exterior.value T.vector l)
        (w - diagonal n (R.val⁻¹ • planeLift y)) u := by
  let a := diagonal n (R.val⁻¹ • planeLift y)
  have hc := T.system.geometry.conformal
  have h₁ := through (Exterior.differentiable hc (point T z r R y) l hw) u
  have h₂ := (through (Exterior.differentiable hc T.vector l hx) u).const_mul (-((R.val^3)⁻¹))
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => w + t • u) (𝓝 0) (𝓝 w) := by
    simpa using (Stress.Insertion.Radial.ray_deriv w u).continuousAt.tendsto
  have hs : Tendsto (fun t : ℝ => w + t • u - a) (𝓝 0) (𝓝 (w-a)) := ht.sub_const a
  filter_upwards [ht.eventually (Exterior.near hw),hs.eventually (Exterior.near hx)]
    with t ht' hs'
  rw [translated T l z hy ht' hs',add_sub_right_comm]

theorem raise_read (hy : r.val + ‖y‖ ≤ R.val)
    (hw : Good (image w))
    (hx : Good (image (w - diagonal n (R.val⁻¹ • planeLift y)))) (i : Fin 3) :
    Stress.Insertion.Radial.size Δ (image w) * ⟪point T z r R y,P K₁ Δ l (image w) i⟫ =
      -((R.val^3)⁻¹) * action Δ (Exterior.value T.vector l)
        (w - diagonal n (R.val⁻¹ • planeLift y)) (R.val⁻¹ • planeLift y) i := by
  rw [derivative_special T.system.geometry.conformal _ _ hw,slope T l z hy hw hx,
    translated T l z hy hw hx,action,sub_add_cancel]
  ring

theorem lower_read (hy : r.val + ‖y‖ ≤ R.val)
    (hw : Good (image w))
    (hx : Good (image (w - diagonal n (R.val⁻¹ • planeLift y)))) (i : Fin 3) :
    Stress.Insertion.Radial.size Δ (image w) * ⟪point T z r R y,K K₁ Δ l (image w) i⟫ =
      -((R.val^3)⁻¹) * translationDerivative (Exterior.value T.vector l)
        (w - diagonal n (R.val⁻¹ • planeLift y)) i := by
  have he := derivative_translation T.system.geometry.conformal (point T z r R y) l hw i
  rw [slope T l z hy hw hx] at he
  rw [translationDerivative,mul_neg,he,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
