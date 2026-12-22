module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Operator

/-! The first open chain may close on any remaining ordinary label. Transverse insertions contribute no additional endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

def endTerm (a : I) (w : I → ℝ) (k : ℕ) (T : Table I) :=
  (2 * k * w a) • (tap w)^[k-1] T

theorem endTerm_succ (a : I) (w : I → ℝ) (k : ℕ) (T : Table I) :
    endTerm a w (k+1) T = (2*w a) • (tap w)^[k] T + tap w (endTerm a w k T) := by
  cases k with
  | zero =>
    ext p n q
    simp [endTerm,tap_apply,active]
  | succ k =>
    simp only [endTerm,Nat.add_sub_cancel,Function.iterate_succ_apply',Nat.cast_add,
      Nat.cast_one]
    have he (c : ℝ) (U : Table I) : tap w (c • U) = c • tap w U := by
      ext p n q
      simp only [tap_apply,active,Pi.smul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
        ContinuousMap.sum_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [he,← add_smul]
    congr 1
    ring

theorem driven (h : Equation g T) (w : I → ℝ) (k : ℕ) (a : I) (p n : I → ℕ)
    (q : I → ℝ) (hq : 0 ≤ q) :
    active a ((tap w)^[k] T) p n q =
      stay a q (close a ((tap w)^[k] T) p n + endTerm a w k T p n) +
        ∑ j, g.jump a j * stay a q (active j ((tap w)^[k] T) p n) := by
  induction k generalizing p n with
  | zero => simpa [endTerm] using h a p n q hq
  | succ k ih =>
    have he : close a (tap w ((tap w)^[k] T)) p n + endTerm a w (k+1) T p n =
        ∑ x, w x • ((close a ((tap w)^[k] T) (p+unit x) n +
          endTerm a w k T (p+unit x) n) +
          (close a ((tap w)^[k] T) p (n+unit x) + endTerm a w k T p (n+unit x))) := by
      rw [endTerm_succ,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,← add_assoc,
        ← close_tap,tap_apply,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← smul_add,active,add_add_add_comm]
    rw [Function.iterate_succ_apply',he,active_tap]
    simp only [active_tap,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      smul_eq_mul,ih,map_sum,map_smul,map_add]
    have hv (u : I → I → ℝ) :
        (∑ x, w x * ∑ j, g.jump a j * u x j) =
          ∑ j, g.jump a j * ∑ x, w x * u x j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => mul_left_comm ..
    simp only [mul_add,Finset.sum_add_distrib]
    simp_rw [hv]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
