module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The update equation of one period. A column of templates is read again
after each number of long steps, with the powers of the period matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open BoundedContinuousFunction Filter
open scoped Ring Topology

variable {W K V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Columns of templates. -/
abbrev Column (W K : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup K] [NormedSpace ℝ K] := W →L[ℝ] K

/-- The coefficients of the update, as one functional of a bounded
sequence of columns. -/
abbrev Update (W K : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup K] [NormedSpace ℝ K] := Seq (Column W K) →L[ℝ] Column W K

theorem spread_norm (T : Column W K) (y : Seq (W →L[ℝ] W)) (n : ℕ) :
    ‖T.comp (y n)‖ ≤ ‖T‖ * ‖y‖ :=
  (T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (y.norm_apply n) (norm_nonneg _))

/-- Multiply every entry of a sequence of matrices by one column. -/
def spread : Column W K →L[ℝ] Seq (W →L[ℝ] W) →L[ℝ] Seq (Column W K) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun T y => Seq.of (fun n => T.comp (y n)) (‖T‖ * ‖y‖) (spread_norm T y))
      (fun T T' y => by ext1 n; exact ContinuousLinearMap.add_comp _ _ _)
      (fun a T y => by ext1 n; exact ContinuousLinearMap.smul_comp _ _ _)
      (fun T y z => by ext1 n; exact ContinuousLinearMap.comp_add _ _ _)
      (fun a T y => by ext1 n; exact ContinuousLinearMap.comp_smul _ _ _)) 1 fun T y => by
    rw [one_mul]
    exact Seq.norm_of (by positivity) (spread_norm T y)

theorem spread_apply (T : Column W K) (y : Seq (W →L[ℝ] W)) (n : ℕ) :
    spread T y n = T.comp (y n) := rfl

variable [CompleteSpace W]

/-- The matrix which carries a column one long step outwards. -/
def carry (k : ℕ) (M : W →L[ℝ] W) : W →L[ℝ] W := ((1+M)⁻¹ʳ)^k

omit [CompleteSpace W] in
theorem carry_zero (k : ℕ) : carry k (0 : W →L[ℝ] W) = 1 := by
  rw [carry,add_zero,Ring.inverse_one,one_pow]

theorem carry_analytic (k : ℕ) : AnalyticAt ℝ (carry k) (0 : W →L[ℝ] W) := by
  have h : AnalyticAt ℝ Ring.inverse ((1 : W →L[ℝ] W) + 0) := by
    rw [add_zero]
    exact analyticAt_inverse 1
  exact ((h.comp (analyticAt_const.add analyticAt_id)).pow k)

variable {θ : ℝ} {k : ℕ}

theorem powers_carry (h : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) :
    AnalyticAt ℝ (fun M : W →L[ℝ] W => powers θ (carry k M)) 0 :=
  (powers_analytic h).comp_of_eq (carry_analytic k) (carry_zero k)

/-- The first variation of the powers of the carried matrix. -/
theorem powers_carry_deriv (h : |θ| * ‖(1 : W →L[ℝ] W)‖ < 1) (s : W →L[ℝ] W) (n : ℕ) :
    fderiv ℝ (fun M : W →L[ℝ] W => powers θ (carry k M)) 0 s n =
      (-(k * ((n+1:ℝ) * θ^n))) • s := by
  have hi : HasFDerivAt Ring.inverse (-ContinuousLinearMap.id ℝ (W →L[ℝ] W)) (1 : W →L[ℝ] W) := by
    have := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (W →L[ℝ] W)ˣ)
    refine this.congr_fderiv ?_
    ext1 x
    simp
  have ha : HasFDerivAt (fun M : W →L[ℝ] W => 1 + M) (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) 0 :=
    (hasFDerivAt_id (0 : W →L[ℝ] W)).const_add 1
  have h₁ : HasFDerivAt (fun M : W →L[ℝ] W => (1+M)⁻¹ʳ) (-ContinuousLinearMap.id ℝ (W →L[ℝ] W)) 0 := by
    have := HasFDerivAt.comp (g := Ring.inverse) (f := fun M : W →L[ℝ] W => 1 + M)
      (0 : W →L[ℝ] W) (by rw [add_zero]; exact hi) ha
    exact this
  have h₂ : HasFDerivAt (carry (W := W) k)
      (((k:ℝ) • ContinuousLinearMap.id ℝ (W →L[ℝ] W)).comp
        (-ContinuousLinearMap.id ℝ (W →L[ℝ] W))) 0 := by
    refine HasFDerivAt.comp (g := fun S : W →L[ℝ] W => S^k)
      (f := fun M : W →L[ℝ] W => (1+M)⁻¹ʳ) (0 : W →L[ℝ] W) ?_ h₁
    rw [add_zero,Ring.inverse_one]
    exact pow_deriv k
  have h₃ := HasFDerivAt.comp (g := powers θ) (f := carry (W := W) k) (0 : W →L[ℝ] W)
    (by rw [carry_zero]; exact (powers_analytic h).differentiableAt.hasFDerivAt) h₂
  rw [show (fun M : W →L[ℝ] W => powers θ (carry k M)) = powers θ ∘ carry k from rfl,h₃.fderiv]
  change fderiv ℝ (powers θ) 1 ((k:ℝ) • (-s)) n = _
  rw [powers_deriv h,smul_neg,smul_neg,smul_smul,neg_smul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
