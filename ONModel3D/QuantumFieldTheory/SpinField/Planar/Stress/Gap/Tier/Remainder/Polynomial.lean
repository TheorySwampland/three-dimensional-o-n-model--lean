module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Fifth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Vector

/-! # Half-turn polynomials on the low-spin sectors

These polynomials interpolate the real and imaginary parts of the
rotation by π at the allowed weights. Their squares and their adjoints
can therefore be checked without exponentiating an unbounded operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x y : E} {i : Fin 3} {m : ℕ} {T : Module.End ℝ E}

/-- The half turn on each spin allowed at energy at most three. -/
def rotor (m : ℕ) (T : Module.End ℝ E) : Module.End ℝ E :=
  match m with
  | 0 => 1
  | 1 => (2:ℝ) • T
  | 2 => 1 + (2:ℝ) • T^2
  | 3 => (7/3:ℝ) • T + (4/3:ℝ) • T^3
  | 4 => 1 + (8/3:ℝ) • T^2 + (2/3:ℝ) • T^4
  | _ => 0

theorem rotor_zero (T : Module.End ℝ E) (x : E) : rotor 0 T x = x := rfl
theorem rotor_one (T : Module.End ℝ E) (x : E) : rotor 1 T x = (2:ℝ) • T x := rfl
theorem rotor_two (T : Module.End ℝ E) (x : E) :
    rotor 2 T x = x + (2:ℝ) • T (T x) := rfl
theorem rotor_three (T : Module.End ℝ E) (x : E) :
    rotor 3 T x = (7/3:ℝ) • T x + (4/3:ℝ) • T (T (T x)) := rfl
theorem rotor_four (T : Module.End ℝ E) (x : E) :
    rotor 4 T x = x + (8/3:ℝ) • T (T x) + (2/3:ℝ) • T (T (T (T x))) := rfl
theorem rotor_half (A : Action E) (i : Fin 3) (x : E) :
    rotor 4 (A.T i) x = half A i x := rfl

theorem square_one (h : T (T x) = -((1/4:ℝ) • x)) :
    rotor 1 T (rotor 1 T x) = -x := by
  rw [rotor_one,rotor_one,map_smul,h]
  module

theorem square_two (h : T (T (T x)) = -T x) : rotor 2 T (rotor 2 T x) = x := by
  simp only [rotor_two,map_add,map_smul,h,map_neg]
  module

theorem square_three (h : Fourth T x) : rotor 3 T (rotor 3 T x) = -x := by
  unfold Fourth at h
  have hh := congrArg T (congrArg T h)
  simp only [map_add,map_smul,map_zero] at hh
  simp only [rotor_three,map_add,map_smul]
  linear_combination (norm := module) (16/9:ℝ) • h + (16/9:ℝ) • hh

theorem square_four (h : Fifth T x) : rotor 4 T (rotor 4 T x) = x := by
  unfold Fifth at h
  have h₁ := congrArg T h
  have h₃ := congrArg T (congrArg T h₁)
  simp only [map_add,map_smul,map_zero] at h₁ h₃
  simp only [rotor_four,map_add,map_smul]
  linear_combination (norm := module) (4/3:ℝ) • h₁ + (4/9:ℝ) • h₃

theorem axis_square (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hx : x ∈ V) (hs : A.Spin m x) (hm : m ≤ 4) (i : Fin 3) :
    rotor m (A.T i) (rotor m (A.T i) x) = ((-1:ℝ)^m) • x := by
  interval_cases m
  · simp [rotor_zero]
  · simpa using square_one (spinor_axis h hb hv hx hs i)
  · norm_num
    exact square_two (vector_axis h hb hv hx hs i)
  · norm_num
    exact square_three (fourth h hb hv hx hs i)
  · norm_num
    exact square_four (fifth h hb hv hx hs i)

theorem rotor_mem (ht : ∀ z ∈ V, T z ∈ V) (hx : x ∈ V) (m : ℕ) :
    rotor m T x ∈ V := by
  match m with
  | 0 => exact hx
  | 1 => exact V.smul_mem _ (ht _ hx)
  | 2 => exact V.add_mem hx (V.smul_mem _ (ht _ (ht _ hx)))
  | 3 => exact V.add_mem (V.smul_mem _ (ht _ hx)) (V.smul_mem _ (ht _ (ht _ (ht _ hx))))
  | 4 =>
    exact V.add_mem (V.add_mem hx (V.smul_mem (8/3:ℝ) (ht _ (ht _ hx))))
      (V.smul_mem (2/3:ℝ) (ht _ (ht _ (ht _ (ht _ hx)))))
  | _+5 => exact V.zero_mem

theorem power_adjoint (ht : ∀ z ∈ V, T z ∈ V)
    (h : ∀ x ∈ V, ∀ y ∈ V, B (T x) y = -B x (T y))
    (hx : x ∈ V) (hy : y ∈ V) (n : ℕ) :
    B ((T^n) x) y = (-1:ℝ)^n * B x ((T^n) y) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hp (k : ℕ) : (T^k) y ∈ V := by
      induction k with
      | zero => simpa using hy
      | succ k hk => rw [pow_succ',mul_apply_eq_comp]; exact ht _ hk
    rw [pow_succ T,mul_apply_eq_comp,mul_apply_eq_comp,ih (ht _ hx),h x hx _ (hp n),
      pow_succ]
    rw [show T ((T^n) y) = (T^n) (T y) by
      rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_succ',pow_succ]]
    ring

theorem rotor_adjoint (ht : ∀ z ∈ V, T z ∈ V)
    (h : ∀ x ∈ V, ∀ y ∈ V, B (T x) y = -B x (T y))
    (hx : x ∈ V) (hy : y ∈ V) (hm : m ≤ 4) :
    B (rotor m T x) y = (-1:ℝ)^m * B x (rotor m T y) := by
  have h₁ := h x hx y hy
  have h₂ := power_adjoint ht h hx hy 2
  have h₃ := power_adjoint ht h hx hy 3
  have h₄ := power_adjoint ht h hx hy 4
  interval_cases m <;>
    simp only [rotor,one_apply_eq_self,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      smul_eq_mul,h₁,h₂,h₃,h₄] <;> ring

theorem rotor_invariant (ht : ∀ z ∈ V, T z ∈ V)
    (h : ∀ x ∈ V, ∀ y ∈ V, B (T x) y = -B x (T y))
    (hx : x ∈ V) (hy : y ∈ V) (hm : m ≤ 4)
    (hs : rotor m T (rotor m T y) = ((-1:ℝ)^m) • y) :
    B (rotor m T x) (rotor m T y) = B x y := by
  rw [rotor_adjoint ht h hx (rotor_mem ht hy _) hm,hs,map_smul,smul_eq_mul,
    ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
