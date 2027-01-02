module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Polynomial

/-! Expand the top real coefficient against arbitrary jets using the monomial basis of the real factor. Only n+1 channels enter at order n, with no dimension-dependent operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Valuation (reduction reduction_surjective)
open scoped Classical Topology

variable {f g : ℝ → ℝ} {K L C B : ℝ} {n : ℕ}

def remainder (n : ℕ) (j : Fin (n+1)) : Module.Dual ℝ (Jet ℂ n) :=
  (top n).comp (LinearMap.mulLeft ℝ (reduction n (PowerSeries.X^j.val)))

theorem remainder_reduction (p : PowerSeries ℂ) (j : Fin (n+1)) :
    remainder n j (reduction n p) = (PowerSeries.coeff (n-j.val) p).re := by
  change top n (reduction n (PowerSeries.X^j.val) * reduction n p) = _
  rw [← map_mul,top_reduction,PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem remainder_jet (j : Fin (n+1)) :
    remainder n j (Probe.jet n f) = Arc.coeff 0 f (n-j.val) := by
  rw [Probe.jet,remainder_reduction,Probe.series_at,Complex.ofReal_re]

theorem product_top (f : ℝ → ℝ) (z : Jet ℂ n) :
    top n (Probe.jet n f * z) =
      ∑ j : Fin (n+1), Arc.coeff 0 f j.val * remainder n j z := by
  obtain ⟨p,rfl⟩ := reduction_surjective n z
  rw [Probe.jet,← map_mul,top_reduction,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
  simp only [Complex.re_sum,Complex.mul_re,Probe.series_at,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,remainder_reduction]

theorem Budget.remainder_le (h : Budget f K C) (hk : 1 ≤ K) (j : Fin (n+1)) :
    |remainder n j (Probe.jet n f)| ≤ K^n * C := by
  rw [remainder_jet]
  exact (h.bound _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (Nat.sub_le _ _)) h.charge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
