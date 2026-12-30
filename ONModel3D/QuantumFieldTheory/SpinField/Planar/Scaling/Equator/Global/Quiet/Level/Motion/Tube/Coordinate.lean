module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A rapidity chart on a wedge. The boost parameter of a point is its
first chart coordinate multiplied by the exponential of the complex
parameter. The squared spacelike radius is independent of that parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology

/-- The three coordinates in complex spacetime. -/
def point (z : ℂ) (x : Flat 3) : Fin 3 → ℂ :=
  ![exp (x 1) * sinh (exp z * x 0),exp (x 1) * cosh (exp z * x 0),x 2]

/-- One particle's phase, with the imaginary unit included in c. -/
def single (c z : ℂ) (p x : Flat 3) : ℂ :=
  c * ((p 0 : ℂ) * (exp (x 1) * sinh (exp z * x 0)) +
    p 1 * (exp (x 1) * cosh (exp z * x 0)) + p 2 * x 2)

theorem single_sum (c z : ℂ) (p x : Flat 3) :
    single c z p x = c * ∑ j, (p j : ℂ) * point z x j := by
  rw [Fin.sum_univ_three]
  rfl

theorem single_smooth (c : ℂ) :
    ContDiff ℝ ∞ (fun q : ℂ × Flat 3 × Flat 3 => single c q.1 q.2.1 q.2.2) := by
  have hor : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hC : ContDiff ℝ ∞ cosh := Complex.contDiff_cosh.restrict_scalars ℝ
  have hS : ContDiff ℝ ∞ sinh := Complex.contDiff_sinh.restrict_scalars ℝ
  unfold single
  fun_prop

theorem single_entire (c : ℂ) (p x : Flat 3) : Differentiable ℂ (fun z => single c z p x) := by
  unfold single
  fun_prop

def slope (c z : ℂ) (p x v : Flat 3) : ℂ :=
  let R := exp (x 1)
  let T := exp z * x 0
  c * (R * (cosh T * p 0 + sinh T * p 1) * exp z * v 0 +
    R * (sinh T * p 0 + cosh T * p 1) * v 1 + p 2 * v 2)

theorem single_derivative (c z : ℂ) (p x v : Flat 3) :
    HasLineDerivAt ℝ (single c z p) (slope c z p x v) x v := by
  have h (i : Fin 3) : HasDerivAt (fun t : ℝ => ((x + t • v) i : ℂ)) ((v i : ℝ) : ℂ) 0 := by
    have he : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)
    exact he.ofReal_comp
  have ht := (h 0).const_mul (exp z)
  have ha := (h 1).cexp
  have hd := ((((ha.mul ((Complex.hasDerivAt_sinh _).comp (0:ℝ) ht)).const_mul (p 0 : ℂ)).add
    ((ha.mul ((Complex.hasDerivAt_cosh _).comp (0:ℝ) ht)).const_mul (p 1 : ℂ))).add ((h 2).const_mul (p 2 : ℂ))).const_mul c
  unfold HasLineDerivAt single
  convert hd using 1 <;> first | rfl | (simp only [slope,Function.comp_apply,zero_smul,add_zero]; ring)

/-- Coefficients for recovering a momentum coordinate from the phase gradients. -/
def dual (c : ℂ) (i j : Fin 3) (z : ℂ) (x : Flat 3) : ℂ :=
  let a := (c * exp (x 1) * exp z)⁻¹
  let b := (c * exp (x 1))⁻¹
  let t := exp z * x 0
  ![![a * cosh t,-b * sinh t,0],![-a * sinh t,b * cosh t,0],![0,0,c⁻¹]] i j

theorem dual_smooth (c : ℂ) (i j : Fin 3) :
    ContDiff ℝ ∞ (dual c i j).uncurry := by
  have hor : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hC : ContDiff ℝ ∞ cosh := Complex.contDiff_cosh.restrict_scalars ℝ
  have hS : ContDiff ℝ ∞ sinh := Complex.contDiff_sinh.restrict_scalars ℝ
  change ContDiff ℝ ∞ (fun q : ℂ × Flat 3 => dual c i j q.1 q.2)
  fin_cases i <;> fin_cases j <;> simp [dual] <;>
    fun_prop (disch := simp)

theorem single_inverse {c : ℂ} (hc : c ≠ 0) (z : ℂ) (p x : Flat 3) (i : Fin 3) :
    (p i : ℂ) = ∑ j, dual c i j z x * slope c z p x (Pi.single j 1) := by
  rw [Fin.sum_univ_three]
  have h := cosh_sq_sub_sinh_sq (exp z * x 0)
  fin_cases i <;> simp [dual,slope] <;> field_simp
  · linear_combination -(p 0 : ℂ) * h
  · linear_combination -(p 1 : ℂ) * h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
