module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Edge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Four scalar coefficients for the real windows, their quadrature
partners and their band tests. The coefficients are entire in the disk
coordinate and real on its diameter, even for a complex scalar trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex Polynomial
open scoped Real ComplexConjugate

structure Param where
  b : ℝ
  t : ℝ
  p : ℝ[X]
  q : ℝ[X]
  v : ℝ[X]
  hq : q.coeff 0 = 0
  hv : v.coeff 0 = 0

namespace Param
variable (a : Param)

def radial (z : ℂ) := exp (model 0 a.b a.p 0 z)

def first (z : ℂ) := a.radial z * cos (aeval z a.q)

def second (z : ℂ) := a.radial z * sin (aeval z a.q)

def test (z : ℂ) := (a.t : ℂ) * aeval z a.v

def scalar (z : ℂ) : Fin 4 → ℂ :=
  ![a.first z, -a.second z, a.test z * a.second z, a.test z * a.first z]

def slope : Fin 4 → ℂ :=
  ![(a.b : ℂ) / 4, -(a.q.coeff 1 : ℂ) / 4, 0, (a.t : ℂ) * a.v.coeff 1 / 4]

@[simp] theorem radial_zero : a.radial 0 = 1 := by simp [radial, model]

@[simp] theorem first_zero : a.first 0 = 1 := by
  simp [first, ← coeff_zero_eq_aeval_zero', a.hq]

@[simp] theorem second_zero : a.second 0 = 0 := by
  simp [second, ← coeff_zero_eq_aeval_zero', a.hq]

@[simp] theorem test_zero : a.test 0 = 0 := by
  simp [test, ← coeff_zero_eq_aeval_zero', a.hv]

theorem scalar_zero : a.scalar 0 = ![1, 0, 0, 0] := by
  simp [scalar]

theorem diff (i : Fin 4) : Differentiable ℂ (fun z => a.scalar z i) := by
  have hu : Differentiable ℂ a.radial := (model_diff _ _ _ _).cexp
  have hq : Differentiable ℂ (fun z : ℂ => aeval z a.q) :=
    fun z => (a.q.hasDerivAt_aeval z).differentiableAt
  have hv : Differentiable ℂ (fun z : ℂ => aeval z a.v) :=
    fun z => (a.v.hasDerivAt_aeval z).differentiableAt
  have hf : Differentiable ℂ a.first := hu.mul hq.ccos
  have hg : Differentiable ℂ a.second := hu.mul hq.csin
  have ht : Differentiable ℂ a.test := hv.const_mul _
  fin_cases i
  · exact hf
  · exact hg.neg
  · exact ht.mul hg
  exact ht.mul hf

theorem scalar_real (u : ℝ) (i : Fin 4) : ∃ r : ℝ, a.scalar u i = r := by
  have he (p : ℝ[X]) : aeval (u : ℂ) p = ((p.eval u : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  apply conj_eq_iff_real.mp
  fin_cases i <;>
    simp [scalar, first, second, test, radial, model, he, ← exp_conj, ← sin_conj, ← cos_conj]

private theorem poly_deriv (p : ℝ[X]) :
    HasDerivAt (fun u : ℝ => aeval (disk u) p) ((p.coeff 1 : ℂ) * (1 / 4)) 0 := by
  have hd : HasDerivAt (fun z : ℂ => aeval z p) (p.coeff 1 : ℂ) 0 := by
    simpa [← coeff_zero_eq_aeval_zero', coeff_derivative] using! p.hasDerivAt_aeval (0 : ℂ)
  apply HasDerivAt.comp_ofReal (e := fun z => aeval (disk z) p)
  rw [ofReal_zero]
  exact (show HasDerivAt (fun z : ℂ => aeval z p) _ (disk 0) by rwa [disk_zero]).comp 0 disk_deriv

theorem derivative (i : Fin 4) :
    HasDerivAt (fun u : ℝ => a.scalar (disk u) i) (a.slope i) 0 := by
  have hu : HasDerivAt (fun u : ℝ => a.radial (disk u)) ((a.b : ℂ) / 4) 0 := by
    simpa [radial, majorant, model, div_eq_mul_inv] using! (majorant_deriv 0 a.b a.p 0).cexp
  have hq : aeval (0 : ℂ) a.q = 0 := by simp [← coeff_zero_eq_aeval_zero', a.hq]
  have hf : HasDerivAt (fun u : ℝ => a.first (disk u)) ((a.b : ℂ) / 4) 0 := by
    simpa [first, hq] using! hu.mul ((Complex.hasDerivAt_cos _).comp (0:ℝ) (poly_deriv a.q))
  have hg : HasDerivAt (fun u : ℝ => a.second (disk u)) ((a.q.coeff 1 : ℂ) * (1/4)) 0 := by
    simpa [second, hq] using! hu.mul ((Complex.hasDerivAt_sin _).comp (0:ℝ) (poly_deriv a.q))
  have ht := (poly_deriv a.v).const_mul (a.t : ℂ)
  fin_cases i
  · exact hf
  · exact hg.neg.congr_deriv (by simp [slope, div_eq_mul_inv])
  · exact (ht.mul hg).congr_deriv (by simp [slope, ← coeff_zero_eq_aeval_zero', a.hv])
  exact (ht.mul hf).congr_deriv (by simp [slope, ← coeff_zero_eq_aeval_zero', a.hv]; ring)

end Param
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
