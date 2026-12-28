module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.ContinuousMap.Algebra
import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Moment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Two orthogonal expansions of the same edge reading. The real
basis is indexed by spin colours. In the character basis the opposite
orientations contract and each contracted pair has weight two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Stiffness.Spectator (hasDerivAt_re hasDerivAt_im)

/-- False selects real coordinates, true selects complex charges. -/
def dual (m : Bool) (c : Fin 2) : Fin 2 := if m then 1 - c else c

def size (m : Bool) : ℝ := if m then 2 else 1

def weight (m : Bool) : ℝ := (size m)⁻¹

def a (m : Bool) (c : Fin 2) : ℂ := if m || c == 0 then 1 else 0

def b (m : Bool) (c : Fin 2) : ℂ :=
  if m then if c = 0 then Complex.I else -Complex.I else if c = 0 then 0 else 1

def form (m : Bool) (c : Fin 2) (z : Circle) : ℂ :=
  a m c * XY.re z + b m c * XY.im z

def tangent (m : Bool) (c : Fin 2) (z : Circle) : ℂ :=
  -(a m c * XY.im z) + b m c * XY.re z

@[simp] theorem dual_dual (m : Bool) (c : Fin 2) : dual m (dual m c) = c := by
  cases m <;> fin_cases c <;> decide

@[simp] theorem dual_real (c : Fin 2) : dual false c = c := rfl

theorem dual_flip {m : Bool} {c d : Fin 2} : dual m c = d ↔ c = dual m d := by
  constructor <;> rintro rfl <;> simp

theorem weight_size (m : Bool) : weight m * size m = 1 := by
  cases m <;> norm_num [weight, size]

theorem form_cont (m : Bool) (c : Fin 2) : Continuous (form m c) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp XY.continuous_re)).add (continuous_const.mul (Complex.continuous_ofReal.comp XY.continuous_im))

theorem tangent_cont (m : Bool) (c : Fin 2) : Continuous (tangent m c) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp XY.continuous_im)).neg.add
    (continuous_const.mul (Complex.continuous_ofReal.comp XY.continuous_re))

theorem form_deriv (m : Bool) (c : Fin 2) (z : Circle) (t : ℝ) :
    HasDerivAt (fun u => form m c (Circle.exp u * z)) (tangent m c (Circle.exp t * z)) t := by
  refine ((((hasDerivAt_re z t).ofReal_comp.const_mul (a m c)).add
    ((hasDerivAt_im z t).ofReal_comp.const_mul (b m c)))).congr_deriv ?_
  simp only [tangent, Complex.ofReal_neg, mul_neg]

theorem tangent_deriv (m : Bool) (c : Fin 2) (z : Circle) (t : ℝ) :
    HasDerivAt (fun u => tangent m c (Circle.exp u * z)) (-form m c (Circle.exp t * z)) t := by
  refine ((((hasDerivAt_im z t).ofReal_comp.const_mul (a m c)).neg.add
    ((hasDerivAt_re z t).ofReal_comp.const_mul (b m c)))).congr_deriv ?_
  simp only [form, Complex.ofReal_neg, mul_neg]
  ring

theorem form_plus (z : Circle) : form true 0 z = (z : ℂ) := by
  simp only [form, a, b, XY.re, XY.im]
  simp [mul_comm Complex.I, Complex.re_add_im]

theorem form_minus (z : Circle) : form true 1 z = conj (z : ℂ) := by
  simp only [form, a, b, XY.re, XY.im]
  apply Complex.ext <;> simp

theorem contract (m : Bool) (c d : Fin 2) (z : Circle) :
    tangent m c z * tangent m d z + form m c z * form m d z =
      if d = dual m c then (size m : ℂ) else 0 := by
  have hu : ((XY.re z : ℂ) ^ 2 + (XY.im z : ℂ) ^ 2) = 1 := by
    have he := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at he
    unfold XY.re XY.im
    exact_mod_cast (by simpa only [sq] using he.symm :
      (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1)
  calc
    _ = (a m c * a m d + b m c * b m d) *
        ((XY.re z : ℂ) ^ 2 + (XY.im z : ℂ) ^ 2) := by unfold tangent form; ring
    _ = _ := by
      rw [hu, mul_one]
      cases m <;> fin_cases c <;> fin_cases d <;>
        norm_num [a, b, size, dual, Complex.I_mul_I]

variable {V : Type}

abbrev Config (V : Type) := V → Circle
abbrev Obs (V : Type) := C(Config V, ℂ)

def leg (m : Bool) (c : Fin 2) (x : V) : Obs V :=
  ⟨fun z => form m c (z x), (form_cont m c).comp (continuous_apply _)⟩

def turn (m : Bool) (c : Fin 2) (x : V) : Obs V :=
  ⟨fun z => tangent m c (z x), (tangent_cont m c).comp (continuous_apply _)⟩

def pair (m : Bool) (c : Fin 2) (x y : V) : Obs V :=
  weight m • (leg m c x * leg m (dual m c) y)

@[simp] theorem pair_apply (m : Bool) (c : Fin 2) (x y : V) (z : Config V) :
    pair m c x y z = (weight m : ℂ) * (form m c (z x) * form m (dual m c) (z y)) := rfl

theorem pair_sum_apply (m : Bool) (x y : V) (z : Config V) :
    (∑ c, pair m c x y) z = (XY.re (z x / z y) : ℂ) := by
  rw [ContinuousMap.sum_apply, Fin.sum_univ_two]
  cases m <;> apply Complex.ext <;>
    norm_num [form, a, b, weight, size, dual, XY.re, XY.im, div_eq_mul_inv,
      Circle.coe_mul, Circle.coe_inv_eq_conj] <;> ring

theorem pair_sum_eq (x y : V) :
    (∑ c, pair false c x y) = ∑ c, pair true c x y := by
  ext z : 1
  rw [pair_sum_apply, pair_sum_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
