module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Share
import Mathlib.Tactic.Linarith

/-! At a fixed split, the scalar product reads one unit of charge on a vertical
edge. The mixed fourth harmonic reads twice that charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open PhaseDiagram
open Moderate.Coupling
open QuantumFieldTheory.SpinField.Critical
open Split (x)
open scoped ComplexConjugate unitInterval

variable {V : Type} {d : V → ℝ}

/-- The charge of the vertical edge. -/
def rung (i : V) : XY.Charge (V ⊕ V) := XY.evaluation (Sum.inl i) / XY.evaluation (Sum.inr i)

theorem rung_apply (i : V) (z : V ⊕ V → Circle) :
    rung i z = z (.inl i) / z (.inr i) := rfl

/-- The product of the two radii at the endpoints of a vertical edge. -/
def amplitude (d : V → ℝ) (q : V → I) (i : V) := √(x d q i) * √((d - x d q) i)

theorem amplitude_nonneg (d : V → ℝ) (q : V → I) (i : V) :
    0 ≤ amplitude d q i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem amplitude_sq (hd : d ∈ Set.Icc 0 1) (q : V → I) (i : V) :
    amplitude d q i ^ 2 = x d q i * (d - x d q) i := by
  rw [amplitude, mul_pow, Real.sq_sqrt (x_unit hd q i).1, Real.sq_sqrt (complement_unit hd q i).1]

theorem amplitude_sq_le_one (hd : d ∈ Set.Icc 0 1) (q : V → I) (i : V) :
    amplitude d q i ^ 2 ≤ 1 := by
  rw [amplitude_sq hd]
  exact (mul_le_of_le_one_right (x_unit hd q i).1 (complement_unit hd q i).2).trans (x_unit hd q i).2

theorem sqrt_first (hd : 0 ≤ d) (q : V → I) (i : V) :
    √(x d q i) = √(d i) * √(q i).val :=
  Real.sqrt_mul (hd i) _

theorem sqrt_second (hd : 0 ≤ d) (q : V → I) (i : V) :
    √((d - x d q) i) = √(d i) * √(1 - (q i).val) := by
  rw [← Real.sqrt_mul (hd i), mul_sub, mul_one]
  rfl

theorem amplitude_eq (hd : 0 ≤ d) (q : V → I) (i : V) :
    amplitude d q i = d i * (√(q i).val * √(1 - (q i).val)) := by
  rw [amplitude, sqrt_first hd, sqrt_second hd, mul_mul_mul_comm, Real.mul_self_sqrt (hd i)]

theorem cross_eq (d : V → ℝ) (η : V → Spin 4) (i : V) :
    cross d η i = d i * (Charge.planar 0 1 (η i).val * conj (Charge.planar 2 3 (η i).val)).re := by
  simp [cross, Charge.planar]

theorem cross_fill (hd : 0 ≤ d) (q : V → I) (z : V ⊕ V → Circle) (i : V) :
    cross d (fill q z) i = amplitude d q i * XY.re (rung i z) := by
  rw [cross_eq, amplitude_eq hd]
  simp only [fill, mix, share, deal, planar_blend_first axes, planar_blend_second axes,
    planePolar_inner, total_eq, both_eq_one, one_mul, Function.comp_apply, rung_apply, mul_assoc]

theorem re_double (z : Circle) : XY.re (z ^ 2) = 2 * XY.re z ^ 2 - 1 := by
  have h := XY.real_div z z
  rw [div_self', show XY.re 1 = 1 by simp [XY.re]] at h
  rw [sq, XY.real_mul]
  linarith

theorem harmonic_fill (hd : d ∈ Set.Icc 0 1) (q : V → I) (z : V ⊕ V → Circle) (i : V) :
    harmonic d (fill q z) i = amplitude d q i ^ 2 * XY.re ((rung i ^ 2) z) := by
  rw [harmonic, cross_fill hd.1, left_fill, right_fill, ← amplitude_sq hd,
    show (rung i ^ 2) z = rung i z ^ 2 by rfl, re_double]
  ring

theorem outer_diag (τ : Spin 4) : outer 0 1 2 3 τ τ = 0 := by
  have h (a b : Fin (4 : ℕ+)) :
      (Charge.planar a b τ.val * conj (Charge.planar a b τ.val)).re = Moderate.planar a b τ := by
    simp [Charge.planar, Moderate.planar, sq]
  rw [outer, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, h, h,
    ← sub_add_eq_sub_sub, ← both, both_eq_one, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
