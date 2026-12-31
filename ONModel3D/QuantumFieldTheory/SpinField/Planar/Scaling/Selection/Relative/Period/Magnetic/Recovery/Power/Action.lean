module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Series

/-! Lift summability of derivative powers from the real fixed point
to every finite stationary arc. No bound on the other coefficients
of the derivative is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n M : ℕ}

def diagonal (n : ℕ) (B : X →L[ℝ] X) : Values n X →L[ℝ] Values n X :=
  ContinuousLinearMap.pi fun i => B.comp (ContinuousLinearMap.proj i)

theorem diagonal_pow (n : ℕ) (B : X →L[ℝ] X) (k : ℕ) (v : Values n X) (i : Index n) :
    (diagonal n B ^ k) v i = (B^k) (v i) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ' (diagonal n B),pow_succ' B]
    exact congrArg B ih

theorem diagonal_series (n : ℕ) {B : X →L[ℝ] X} (h : Summable fun k : ℕ => ‖B^k‖) :
    Summable fun k : ℕ => ‖diagonal n B ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg (diagonal n B ^ k)) (fun k => ?_) h
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (B^k)) (fun v => ?_)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i => ?_
  rw [diagonal_pow]
  exact ((B^k).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm v i) (norm_nonneg _))

theorem apply_pure (n : ℕ) (B : X →L[ℝ] X) :
    apply (pure (1 : Jet ℂ n) B) = diagonal n B := by
  refine ContinuousLinearMap.ext fun v => expand_ext fun f => ?_
  rw [swap]
  simp only [evaluate_pure,mul_smul_comm,mul_one,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  rfl

theorem apply_add (A B : Values n (X →L[ℝ] X)) :
    apply (A+B) = apply A + apply B := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp only [_root_.add_apply,Pi.add_apply,apply_at,smul_add,sum_add_distrib]

theorem summable {A : Values n (X →L[ℝ] X)} {B : X →L[ℝ] X}
    (hb : Base A B) (h : Summable fun k : ℕ => ‖B^k‖) :
    Summable fun k : ℕ => ‖apply A ^ k‖ := by
  obtain ⟨D,hd⟩ := divide hb
  refine triangular (D := apply D) (diagonal_series n h) (shift_nil n) ?_ ?_
  · exact ContinuousLinearMap.ext (commute A _)
  rw [hd,apply_add,apply_pure]
  exact congrArg (diagonal n B + ·) (ContinuousLinearMap.ext (left D _))

theorem sampled [Fintype ι] [DecidableEq ι] [CompleteSpace X]
    {F : ι → MvPowerSeries ι ℝ} (hz : ∀ i, constantCoeff (F i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {L : (ι → ℝ) → X →L[ℝ] X} (hL : AnalyticAt ℝ L 0)
    (h : Summable fun k : ℕ => ‖L 0 ^ k‖) :
    Summable fun k : ℕ => ‖apply (expand hn ψ L) ^ k‖ :=
  summable (expand_base hz hn ψ hL) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power
end
