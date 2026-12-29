module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The signed transfer samples commute with complex conjugation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency Set
open scoped ComplexConjugate

private theorem conj_peak (z : ℂ) : conj (peak z) = peak (conj z) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [peak_of_ne hz,peak_of_ne (by simpa using hz : conj z ≠ 0)]
  rw [map_pow,map_div₀,Complex.sin_conj]

private theorem conj_rise (z : ℂ) : conj (rise z) = rise (conj z) := by
  have he (w : ℂ) : HasDerivAt (conj ∘ rise ∘ conj) (peak w) w := by
    simpa only [conj_peak,starRingEnd_self_apply] using (rise_deriv (conj w)).conj_conj
  have h := isOpen_univ.eqOn_of_deriv_eq (g := conj ∘ rise ∘ conj) isPreconnected_univ
    rise_entire.differentiableOn (fun w _ => (he w).differentiableAt.differentiableWithinAt)
    (fun w _ => (rise_deriv w).deriv.trans (he w).deriv.symm) (mem_univ (0 : ℂ)) (by simp)
  simpa only [Function.comp_apply,starRingEnd_self_apply] using (h (mem_univ (conj z))).symm

private theorem conj_window (odd : Bool) (m : ℕ) :
    conj ∘ window odd m ∘ conj = window odd m := by
  funext z
  cases odd <;>
    simp [window,Frequency.fraction,probe,conj_rise,conj_peak]

private theorem real_derivatives (odd : Bool) (m k : ℕ) :
    conj ∘ iteratedDeriv k (window odd m) ∘ conj = iteratedDeriv k (window odd m) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using conj_window odd m
  | succ k ih => rw [iteratedDeriv_succ,← deriv_conj_conj,ih]

theorem coeff_real (odd : Bool) (m j : ℕ) :
    conj ((test odd m).coeff j) = (test odd m).coeff j := by
  have hr (k : ℕ) :
      conj (iteratedDeriv k (window odd m) 1) = iteratedDeriv k (window odd m) 1 := by
    simpa only [Function.comp_apply,map_one] using congrFun (real_derivatives odd m k) 1
  have hp : (test odd m).map (starRingEnd ℂ) = test odd m := by
    simp only [test,series,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
      map_mul,map_inv₀,map_natCast,hr]
  rw [← Polynomial.coeff_map,hp]

/-- Reflected cells use the same signed coefficients, without a separate
choice of polynomial on conjugate time copies. -/
theorem star_signed (odd : Bool) (m : ℕ) (f : ℤ → ℂ) :
    star (signed odd m f) = signed odd m (fun j => star (f j)) := by
  have hphase : conj (phase odd) = phase odd := by cases odd <;> simp [phase]
  simp only [Complex.star_def,signed,map_sum,map_mul,map_sub,coeff_real,hphase]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
