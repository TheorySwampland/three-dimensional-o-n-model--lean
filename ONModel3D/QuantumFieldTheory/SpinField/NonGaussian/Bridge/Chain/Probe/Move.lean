module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Relative

/-! The magnetic operator commutes with splitting a transverse leg into spent time and a residual double charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

theorem move (g : Graph I E) (Q w : I → ℝ) (hq : 0 ≤ q)
    (k : ℕ) (x : I) (l : List I) (p n : I → ℕ) :
    ((tap w)^[k] (table g Q (x::l))) p n q =
    (Q x-q x)*((tap w)^[k] (table g Q l)) p n q +
      (((tap w)^[k] (table g Q l)) (p+double x) n q +
       ((tap w)^[k] (table g Q l)) p (n+double x) q) / 2 := by
  induction k generalizing p n with
  | zero => exact table_cons g Q hq x l p n
  | succ k ih =>
    simp only [Function.iterate_succ_apply',tap_apply,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,active,ContinuousMap.add_apply]
    conv_rhs =>
      rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih,ih p (n+unit i),add_right_comm p (unit i) (double x),
      add_right_comm n (unit i) (double x)]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
