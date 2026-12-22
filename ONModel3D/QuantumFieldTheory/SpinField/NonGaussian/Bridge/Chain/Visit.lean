module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Action
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Time

/-! A time mark on a complete word can be moved through all other unmarked words. Repeated visits contribute their full multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
variable {I : Type} [DecidableEq I] {q r : I → ℝ} {a b : I} {u v : List I}
    {F H : (I → ℝ) → ℝ≥0∞}

open Set

theorem integrate_spend (x : I) (u : List I) (hf : Measurable F) {T : ℝ} (ht : q x ≤ T) :
    integrate u (spend x T F) q =
      spend x T (integrate u F) q +
        (u.count x : ℝ≥0∞) * primitive x (integrate u F) q := by
  induction u generalizing q with
  | nil => simp [integrate]
  | cons i u ih =>
    have hF := measurable_integrate u hf
    have hh : integrate (i::u) (spend x T F) q =
        primitive i (spend x T (integrate u F)) q +
          (u.count x : ℝ≥0∞) * primitive x (primitive i (integrate u F)) q := by
      rw [integrate,primitive_comm x i hF,primitive,primitive,primitive,
        ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      have hm : Measurable (fun t => spend x T (integrate u F) (Function.update q i t)) :=
        (measurable_spend _ _ hF).comp (measurable_change i q)
      rw [← lintegral_add_left hm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t h => ih ?_
      exact ((record_le (a := i) (h := initial q) h.2.le) x).trans ht
    rw [hh,integrate]
    by_cases he : i = x
    · subst i
      rw [primitive_spend _ hF ht,List.count_cons_self,Nat.cast_add,Nat.cast_one]
      ring
    rw [primitive_other he hF,List.count_cons_of_ne he]

def visits (x : I) (b : Kernel I) : Kernel I := fun u => b u * u.count x

def timed (x : I) (b : Kernel I) (F : Reading I) (q : I → ℝ) :=
  act b (spend x (q x) F) q

theorem timed_eq (x : I) (b : Kernel I) (hf : Measurable F) :
    timed x b F = act (visits x b) (primitive x F) := by
  funext q
  refine tsum_congr fun u => ?_
  rw [integrate_spend x u hf le_rfl,spend,sub_self,ENNReal.ofReal_zero,zero_mul,zero_add,
    visits,integrate_primitive _ _ hf,mul_assoc]

variable [Countable I]

theorem primitive_act (x : I) (b : Kernel I) (hf : Measurable F) :
    primitive x (act b F) = act b (primitive x F) := by
  funext q
  have hm (w) : Measurable fun y => b w * integrate w F y :=
    (measurable_integrate w hf).const_mul _
  have he := integrate_sum [x] hm q
  refine he.trans (tsum_congr fun u => ?_)
  exact (integrate_smul [x] (measurable_integrate u hf) _ q).trans
    (congrArg (fun f => b u * f q) (integrate_primitive u x hf).symm)

theorem timed_comm (x : I) (b c : Kernel I) (hf : Measurable F) :
    timed x b (act c F) = act c (timed x b F) := by
  rw [timed_eq _ _ (measurable_act c hf),primitive_act _ _ hf,
    act_comm _ _ (measurable_primitive _ hf),timed_eq _ _ hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
