module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Isotropy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! Rotating a diameter and taking angular derivatives at the north
pole. The skew relation will follow directly from the translation Gram
formula at two undifferentiated diameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point 2 → E} {x y : Point 2}

def twist (i j : Fin 3) (F : Point 2 → E) (x : Point 2) : E :=
  fderiv ℝ F x (x j • e i - x i • e j)

theorem Regular.twist (hf : Regular F) (i j : Fin 3) :
    Regular (twist i j F) := by
  intro x hx
  exact (hf.gradient x hx).clm_apply (by fun_prop)

theorem twist_zero (i : Fin 3) (F : Point 2 → E) : twist i i F = 0 := by
  funext x
  simp [twist]

theorem twist_reverse (i j : Fin 3) (F : Point 2 → E) : twist j i F = -twist i j F := by
  funext x
  rw [twist, Pi.neg_apply, twist, ← map_neg, neg_sub]

theorem twist_axis (hf : Regular F) {i : Fin 3} (hi : 0 ≠ i) :
    twist i 0 F ∘ arc (e 0) (e i) = deriv (F ∘ arc (e 0) (e i)) := by
  funext t
  rw [Function.comp_apply, twist, hf.along (pair_e hi)]
  congr 1
  have h₀ : arc (e 0) (e i) t 0 = cos t := by simp [arc, e, axis, hi]
  have hi' : arc (e 0) (e i) t i = sin t := by simp [arc, e, axis, hi.symm]
  rw [h₀, hi', speed]
  module

theorem first_twist (hf : Regular F) {i : Fin 3} (hi : 0 ≠ i) :
    first (twist i 0 F) (e 0) (e i) = second F (e 0) (e i) := by
  rw [first, twist_axis hf hi, second]

theorem first_reverse (hf : Regular F) {i : Fin 3} (hi : 0 ≠ i) :
    first (twist 0 i F) (e 0) (e i) = -second F (e 0) (e i) := by
  rw [twist_reverse i 0, first]
  change deriv (-(twist i 0 F ∘ arc (e 0) (e i))) 0 = _
  rw [((hf.twist i 0).has_first (pair_e hi)).neg.deriv, first_twist hf hi]

theorem tangent_twist (hf : Regular F) {i j : Fin 3} (hi : 0 ≠ i)
    (hj : 0 ≠ j) (hij : i ≠ j) :
    first (twist i j F) (e 0) (e j) = first F (e 0) (e i) := by
  have he : twist i j F ∘ arc (e 0) (e j) = fun t =>
      (fderiv ℝ F ∘ arc (e 0) (e j)) t (sin t • e i) := by
    funext t
    have h₀ : arc (e 0) (e j) t i = 0 := by simp [arc, e, axis, hi.symm, hij]
    have h₁ : arc (e 0) (e j) t j = sin t := by simp [arc, e, axis, hj.symm]
    rw [Function.comp_apply, twist, h₀, h₁, zero_smul, sub_zero]
    rfl
  rw [first, he, ((hf.has_gradient (pair_e hj)).clm_apply
    ((hasDerivAt_sin 0).smul_const (e i))).deriv, hf.first_eq (pair_e hi)]
  simp only [sin_zero, cos_zero, zero_smul, one_smul, map_zero, zero_add,
    Function.comp_apply, arc_zero]

theorem cross_twist (t : ℝ) :
    (twist 2 0 F ∘ arc (e 0) (e 1)) t =
      (fderiv ℝ F ∘ arc (e 0) (e 1)) t (cos t • e 2) := by
  have h₀ : arc (e 0) (e 1) t 0 = cos t := by simp [arc, e, axis]
  have h₂ : arc (e 0) (e 1) t 2 = 0 := by simp [arc, e, axis]
  rw [Function.comp_apply, twist, h₀, h₂, zero_smul, sub_zero]
  rfl

theorem normal_twist (hf : Regular F) :
    twist 2 0 F (e 0) = first F (e 0) (e 2) := by
  have he := congrFun (twist_axis hf (show (0 : Fin 3) ≠ 2 by decide)) 0
  rw [Function.comp_apply, arc_zero] at he
  exact he

theorem cross_first (hf : Regular F) :
    first (twist 2 0 F) (e 0) (e 1) = hess F (e 0) (e 1) (e 2) := by
  rw [first, funext (cross_twist (F := F)),
    ((hf.has_gradient (pair_e (show (0 : Fin 3) ≠ 1 by decide))).clm_apply
      ((hasDerivAt_cos 0).smul_const (e 2))).deriv]
  simp

theorem arc_perp (t : ℝ) : Ortho (arc (e 0) (e 1) t) (e 2) :=
  ⟨((pair_e (show (0 : Fin 3) ≠ 1 by decide)).rotated t).left, radius_e _,
    by rw [dot_e]; simp [arc, e, axis]⟩

section Skew
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Point 2 → H}

def Skew (U : Point 2 → H) : Prop :=
  ∀ (i j : Fin 3) (x y : Point 2), radius x = 1 → radius y = 1 →
    ⟪twist i j U x, U y⟫ = ⟪U x, twist j i U y⟫

theorem cross_norm (hf : Regular U) (hi : Isotropic U) (t : ℝ) :
    ‖(twist 2 0 U ∘ arc (e 0) (e 1)) t‖ ^ 2 =
      cos t ^ 2 * ‖first U (e 0) (e 2)‖ ^ 2 := by
  rw [cross_twist, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← hi.first_sq hf (arc_perp t) (pair_e (by decide : (0 : Fin 3) ≠ 2)),
    hf.first_eq (arc_perp t)]
  rfl

theorem cross_second (hf : Regular U) (hs : Skew U) :
    ⟪second (twist 2 0 U) (e 0) (e 1), first U (e 0) (e 2)⟫ =
      -⟪second U (e 0) (e 1), second U (e 0) (e 2)⟫ := by
  have ha := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have hb := pair_e (show (0 : Fin 3) ≠ 2 by decide)
  have he (t : ℝ) : ⟪second (twist 2 0 U) (e 0) (e 1), U (arc (e 0) (e 2) t)⟫ =
      ⟪second U (e 0) (e 1), twist 0 2 U (arc (e 0) (e 2) t)⟫ := by
    rw [← second_inner_left (hf.twist 2 0) ha, ← second_inner_left hf ha]
    exact congrArg (fun f : ℝ → ℝ => deriv (deriv f) 0) (funext fun s =>
      hs 2 0 _ _ (ha.rotated s).left (hb.rotated t).left)
  rw [← inner_neg_right, ← first_reverse hf (show (0 : Fin 3) ≠ 2 by decide),
    ← first_inner_right hf hb, ← first_inner_right (hf.twist 0 2) hb]
  exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext he)

end Skew

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
