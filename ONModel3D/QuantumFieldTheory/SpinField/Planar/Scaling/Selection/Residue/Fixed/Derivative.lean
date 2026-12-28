module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Arc
public import UniqueCFT.Analysis.Rigidity.Arc.FormalColumn
import Mathlib.Tactic.Ring

/-! Compare the derivative of a formal substitution with the
Euler derivative on the real analytic arc. The argument is by
induction on the order and applies to every analytic scalar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open PowerSeries Terminal UniqueCFT.Rigidity.Arc Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : Terminal.Arc ι}
    {v : FormalMultilinearSeries ℝ ℝ (ι → ℝ)}

private theorem columns (L : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    ∑ i, L (Pi.single i 1) * x i = L x := by
  have he : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
    funext j
    simp [Pi.single_apply]
  rw [← congrArg L he, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

private theorem differentiated (hr : Represents a v) (n : ℕ) (p : ι → Series)
    (W : ℕ → (ι → ℝ) →L[ℝ] ℝ)
    (hp : ∀ i, ∀ k ≤ n, coeff k (p i) = (W k (Pi.single i 1) : ℂ)) :
    coeff n (∑ i, p i * derivative (a (MvPowerSeries.X i))) =
      ((coeffApply W (euler v.coeff) (n+1) : ℝ) : ℂ) := by
  rw [map_sum, coeffApply, sum_range_succ, Nat.sub_self, euler_zero, map_zero, add_zero,
    Complex.ofReal_sum]
  simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [← columns]
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hp i k hk', coeff_derivative, hr, euler, show n+1-k = n-k+1 by omega, Pi.smul_apply]
  simp only [nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, Nat.cast_succ]
  ring

theorem scalar_coeff (ha : IsLocalHom a) (hr : Represents a v) (hv : v 0 = 0)
    {p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ} {f : (ι → ℝ) → ℝ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    coeff n (a (scalar f)) = ((p.comp v).coeff n : ℂ) := by
  induction n using Nat.strong_induction_on generalizing p f with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, constant ha, scalar_zero,
        FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp_coeff_zero', hp.coeff_zero]
    | succ n =>
      have hn : (n:ℂ)+1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have he (i : ι) (k : ℕ) (hk : k ≤ n) :
          coeff k (a (MvPowerSeries.pderiv i (scalar f))) =
            (((p.derivSeries.comp v).coeff k) (Pi.single i 1) : ℂ) := by
        let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : ι → ℝ)
        have hg : HasFPowerSeriesAt (fun x => fderiv ℝ f x (Pi.single i 1))
            (L.compFormalMultilinearSeries p.derivSeries) 0 := by
          obtain ⟨r, hr⟩ := hp
          exact (L.comp_hasFPowerSeriesOnBall hr.fderiv).hasFPowerSeriesAt
        rw [← scalar_derivative hp.analyticAt hg.analyticAt i .rfl,
          ih k (Nat.lt_succ_of_le hk) hg, Restriction.linear_coeff]
        rfl
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative, derivative_arc a ha,
        differentiated hr n _ (p.derivSeries.comp v).coeff he, ← Restriction.chain p hv, euler]
      simp only [nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, Nat.cast_succ, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
