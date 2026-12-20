module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShearTilt
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Invariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Rotations perpendicular to the applied field in os/vector/shear.md,
lines 23–33. The generator convention sends the derivative of the first
coordinate to the second and that of the second to minus the first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory
open Critical.Charge (Residual)
open Critical.Activation (admissible_homogeneous fieldLaw)

variable {N : ℕ+} {u p q : Fin N} {T : Type}

private theorem rotate_pair {X Y : ℝ → ℝ}
    (hx : ∀ s, HasDerivAt X (Y s) s) (hy : ∀ s, HasDerivAt Y (-X s) s) (t : ℝ) :
    X t = Real.cos t * X 0 + Real.sin t * Y 0 := by
  let G (s : ℝ) := Real.cos (t-s) * X s + Real.sin (t-s) * Y s
  have hd (s : ℝ) : HasDerivAt G 0 s := by
    have ht := (hasDerivAt_id' s).const_sub t
    refine ((ht.cos.fun_mul (hx s)).fun_add (ht.sin.fun_mul (hy s))).congr_deriv ?_
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [G] using h

private theorem turn_coordinates (hpq : p ≠ q) (t : ℝ) (η : T → Spin N) (x : T) :
    (planeTurn p q t η x).val p = Real.cos t * (η x).val p + Real.sin t * (η x).val q ∧
    (planeTurn p q t η x).val q = Real.cos t * (η x).val q - Real.sin t * (η x).val p := by
  let e : Residual p p := ⟨q,hpq.symm,hpq.symm⟩
  let X (s : ℝ) := (planeTurn p q s η x).val p
  let Y (s : ℝ) := (planeTurn p q s η x).val q
  have hx (s) : HasDerivAt X (Y s) s := Critical.Activation.transverse_deriv e x s η
  have hy (s) : HasDerivAt Y (-X s) s := by
    simpa only [ite_true] using! Critical.Activation.longitudinal_deriv e e x s η
  constructor
  · simpa only [X, Y, planeTurn_zero] using rotate_pair hx hy t
  · have h := rotate_pair (X := Y) (Y := fun s => -X s) hy (fun s => (hx s).neg) t
    simpa only [X, Y, planeTurn_zero, mul_neg, sub_eq_add_neg] using h

theorem planeTurn_first (hpq : p ≠ q) (t : ℝ) (η : T → Spin N) (x : T) :
    (planeTurn p q t η x).val p = Real.cos t * (η x).val p + Real.sin t * (η x).val q :=
  (turn_coordinates hpq t η x).1

theorem planeTurn_second (hpq : p ≠ q) (t : ℝ) (η : T → Spin N) (x : T) :
    (planeTurn p q t η x).val q = Real.cos t * (η x).val q - Real.sin t * (η x).val p :=
  (turn_coordinates hpq t η x).2

theorem integral_fieldLaw_planeTurn [AddCommGroup T] [Fintype T] (β : ℝ) (π : Site →+ T)
    (H : ℝ) (hup : u ≠ p) (huq : u ≠ q) (t : ℝ) (F : (T → Spin N) → ℝ) :
    (∫ η, F (planeTurn p q t η) ∂(fieldLaw β π u H).toMeasure) =
      ∫ η, F η ∂(fieldLaw β π u H).toMeasure := by
  let e : Residual p q := ⟨u,hup,huq⟩
  have h := integral_backgroundLaw_planeTurn β π (admissible_homogeneous T e H) e
    (fun _ _ _ he => congrArg (fun r => Real.exp (H * r)) he) hup huq t F
  rw [backgroundLaw_homogeneous] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
