module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Extraction

/-! The even magnetic moment in a transverse background is a power of the same two-endpoint bridge operator. The factorial keeps all labels distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

def pairing (k : ℕ) : ℝ := ((2*k).factorial:ℝ) / k.factorial

theorem pairing_pos (k : ℕ) : 0 < pairing k := by unfold pairing; positivity

theorem pairing_succ (k : ℕ) :
    pairing (k+1) = 2 * (↑(2*k+1):ℝ) * pairing k := by
  rw [pairing,pairing,Nat.mul_succ,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),
    Nat.factorial_succ k]
  push_cast
  field_simp
  ring

theorem step {Q : I → ℝ} (he : Equation g T) (ht : Nonneg Q T) (hw : 0 ≤ w)
    (hq : 0 ≤ q) (hu : q ≤ Q) (k : ℕ) :
    observe ((tap w)^[k+2] T) q = ENNReal.ofReal (2 * (↑(k+1):ℝ)) *
      act (mix g w w) (observe ((tap w)^[k] T)) q := by
  rw [observe,Function.iterate_succ_apply',tap_apply,ContinuousMap.sum_apply,
    ENNReal.ofReal_sum_of_nonneg,mix_apply,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [ContinuousMap.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (hw a),unroll he ht hw hq hu,
      mul_left_comm (ENNReal.ofReal _)]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * (↑(k+1):ℝ)),mul_assoc]
  · intro a _
    exact mul_nonneg (hw _) (add_nonneg (ht.power hw (k+1) _ _ q hq hu) (ht.power hw (k+1) _ _ q hq hu))

theorem even (he : Equation g T) (ht : Nonneg 1 T) (hw : 0 ≤ w)
    (hq : 0 ≤ q) (hu : q ≤ 1) (k : ℕ) :
    observe ((tap w)^[2*k] T) q =
      ENNReal.ofReal (pairing k) * iterate (mix g w w) k (observe T) q := by
  induction k generalizing q with
  | zero => simp [pairing,iterate]
  | succ k ih =>
    rw [Nat.mul_succ,step he ht hw hq hu,pairing_succ,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * (↑(2*k+1):ℝ)),mul_assoc,iterate,
      ← act_scale _ (measurable_iterate _ (observe_measurable T) k)]
    congr 1
    exact le_antisymm (act_mono le_rfl hq hu fun r hr hh => (ih hr hh).le)
      (act_mono le_rfl hq hu fun r hr hh => (ih hr hh).ge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
