module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing

/-! The family of balanced moments is the power of a single weighted word operator acting on the vacuum. Both endpoint weights may have zeros. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {w : I → ℝ} {F : Reading I}

def mix (v w : I → ℝ) : Kernel I :=
  fun u => ∑ a, ENNReal.ofReal (v a) * ∑ b, ENNReal.ofReal (w b) * bare g a b u

def window (v w : I → ℝ) (q : I → ℝ) (F : Reading I) :=
  ∑ a, ENNReal.ofReal (v a) * ∑ b, ENNReal.ofReal (w b) * Marked.total g q a b F

theorem mix_apply (v w : I → ℝ) (F : Reading I) (q : I → ℝ) :
    act (mix g v w) F q =
      ∑ a, ENNReal.ofReal (v a) * ∑ b, ENNReal.ofReal (w b) * act (bare g a b) F q := by
  simp only [act,mix,Finset.sum_mul,mul_assoc]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.tsum_mul_left,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [ENNReal.tsum_mul_left]

theorem mix_read (v w : I → ℝ) (q : I → ℝ) (hF : Measurable F) :
    act (mix g v w) (Z g * F) q = Z g q * window g v w q F := by
  rw [mix_apply,window,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm (Z g q)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [bare_act g hF,mul_left_comm]

def obs (w : I → ℝ) (k : ℕ) (q : I → ℝ) :=
  ENNReal.ofReal (family g w k q)

theorem obs_m (w : I → ℝ) (k : ℕ) : Measurable (obs g w k) :=
  (continuous_family g w k).measurable.ennreal_ofReal

theorem obs_total (hw : 0 ≤ w) (hq : 0 ≤ q) (k : ℕ) (a b : I) :
    ENNReal.ofReal (∫ t, family g w k (t 0) ∂Marked.law g q a b) =
      Marked.total g q a b (obs g w k) := by
  rw [Marked.law_total _ _ _ _ (obs_m g w k),ofReal_integral_eq_lintegral_ofReal
    (integrable_end g hq _ _ (continuous_family g w k)) (Filter.Eventually.of_forall
      fun _ => family_nonneg g hw k _)]
  rfl

theorem obs_succ (hw : 0 ≤ w) (hq : 0 ≤ q) (k : ℕ) :
    obs g w (k+1) q = window g w w q (obs g w k) := by
  have hi (a b : I) : 0 ≤ ∫ t, family g w k (t 0) ∂Marked.law g q a b :=
    integral_nonneg fun _ => family_nonneg g hw k _
  rw [obs,family_succ g hq,window,ENNReal.ofReal_sum_of_nonneg
    (fun a _ => mul_nonneg (hw a) (Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (hi a b)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul (hw a),ENNReal.ofReal_sum_of_nonneg
    (fun b _ => mul_nonneg (hw b) (hi a b))]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun b _ => by rw [ENNReal.ofReal_mul (hw b),
    obs_total g hw hq])

theorem iterate_eq (hw : 0 ≤ w) (k : ℕ) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    iterate (mix g w w) k (Z g) q = Z g q * obs g w k q := by
  induction k generalizing q with
  | zero => simp [iterate,obs,family_zero]
  | succ k ih =>
    rw [iterate,obs_succ g hw hq,← mix_read g w w q (obs_m g w k)]
    exact le_antisymm
      (act_mono le_rfl hq hQ fun _ hr hu => (ih hr hu).le)
      (act_mono le_rfl hq hQ fun _ hr hu => (ih hr hu).ge)

theorem iterate_div (hw : 0 ≤ w) (k : ℕ) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    iterate (mix g w w) k (Z g) q / Z g q = ENNReal.ofReal (family g w k q) := by
  rw [iterate_eq g hw k hq hQ,mul_comm,ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
