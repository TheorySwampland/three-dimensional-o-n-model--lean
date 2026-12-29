module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Diagonal
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! # The energy of a regularized positive transfer step -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy

open Complex

theorem step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
    {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ D : Diagonal E (Fin (Module.finrank ℂ E)),
      D.run (((R⁻¹ : ℝ) : ℂ) * I) = (((1 + ε)⁻¹ : ℝ) : ℂ) • (A + (ε : ℂ) • 1) ∧
      (∀ j, D.value j ≤ R * Real.log ((1 + ε) / ε)) ∧
      ∀ x : E, A x = x → ∀ z : ℂ, D.run z x = x := by
  let hS := hp.toLinearMap.isSymmetric
  let b := hS.eigenvectorBasis rfl
  let a := hS.eigenvalues rfl
  have hpos (j : Fin (Module.finrank ℂ E)) : 0 ≤ a j :=
    hp.toLinearMap.nonneg_eigenvalues rfl j
  have hle (j : Fin (Module.finrank ℂ E)) : a j ≤ 1 := by
    have hev : A (b j) = (a j : ℂ) • b j := hS.apply_eigenvectorBasis rfl j
    calc
      a j = ‖A (b j)‖ := by
        rw [hev, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos j),
          b.norm_eq_one j, mul_one]
      _ ≤ ‖A‖ * ‖b j‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [b.norm_eq_one j, mul_one]
      _ ≤ 1 := hn
  have hcoord (x : E) (j : Fin (Module.finrank ℂ E)) :
      b.repr (A x) j = (a j : ℂ) * b.repr x j :=
    hS.eigenvectorBasis_apply_self_apply rfl x j
  have haε (j : Fin (Module.finrank ℂ E)) : 0 < a j + ε :=
    add_pos_of_nonneg_of_pos (hpos j) he
  have h1ε : 0 < 1 + ε := add_pos zero_lt_one he
  let D : Diagonal E (Fin (Module.finrank ℂ E)) :=
    ⟨b.repr, fun j => R * Real.log ((1 + ε) / (a j + ε)), fun j =>
      mul_nonneg hr.le (Real.log_nonneg ((one_le_div₀ (haε j)).2 (add_le_add (hle j) le_rfl)))⟩
  have hphase (j : Fin (Module.finrank ℂ E)) :
      I * (((R⁻¹ : ℝ) : ℂ) * I) * (D.value j : ℂ) =
        ((-Real.log ((1 + ε) / (a j + ε)) : ℝ) : ℂ) := by
    have hR : ((R⁻¹ : ℝ) : ℂ) * (R : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
    change I * (((R⁻¹ : ℝ) : ℂ) * I) *
      ((R * Real.log ((1 + ε) / (a j + ε)) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    calc
      _ = (I * I) * (((R⁻¹ : ℝ) : ℂ) * (R : ℂ)) *
          (Real.log ((1 + ε) / (a j + ε)) : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I, hR, mul_one, neg_one_mul]
  have htime (j : Fin (Module.finrank ℂ E)) :
      Complex.exp (I * (((R⁻¹ : ℝ) : ℂ) * I) * (D.value j : ℂ)) =
        (((a j + ε) / (1 + ε) : ℝ) : ℂ) := by
    rw [hphase, ← Complex.ofReal_exp, ← Real.log_inv,
      Real.exp_log (inv_pos.mpr (div_pos h1ε (haε j))), inv_div]
  refine ⟨D, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply D.basis.injective
    ext j
    rw [D.coord, htime]
    change _ = b.repr (((((1 + ε)⁻¹ : ℝ) : ℂ) • (A + (ε : ℂ) • 1)) x) j
    rw [_root_.smul_apply, _root_.add_apply, _root_.smul_apply, one_apply_eq_self,
      map_smul, map_add, map_smul]
    change (((a j + ε) / (1 + ε) : ℝ) : ℂ) * b.repr x j =
      (((1 + ε)⁻¹ : ℝ) : ℂ) * (b.repr (A x) j + (ε : ℂ) * b.repr x j)
    rw [hcoord, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  · intro j
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h1ε (haε j))
      (div_le_div_of_nonneg_left h1ε.le he (le_add_of_nonneg_left (hpos j)))) hr.le
  · intro x hx z
    refine D.fixed ?_ z
    intro j hj
    have hne : (a j : ℂ) ≠ 1 := by
      intro ha
      have heq : a j = 1 := Complex.ofReal_injective (ha.trans Complex.ofReal_one.symm)
      apply hj
      change R * Real.log ((1 + ε) / (a j + ε)) = 0
      rw [heq, div_self h1ε.ne', Real.log_one, mul_zero]
    have hc := hcoord x j
    rw [hx] at hc
    change b.repr x j = 0
    refine (mul_eq_zero.mp (show ((a j : ℂ) - 1) * b.repr x j = 0 by
      rw [sub_mul, one_mul, ← hc, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy
end
