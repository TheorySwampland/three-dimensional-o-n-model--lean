module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Identity

/-! Sum a single real magnetic leg over a window. Both orientations contribute the same closing term at a chosen site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

def append (a : I) (T : Table I) : Table I := active a T
def tap (w : I → ℝ) (T : Table I) : Table I := ∑ x, w x • append x T

omit [Fintype I] in
theorem active_append (a x : I) (T : Table I) (p n : I → ℕ) :
    active a (append x T) p n =
      active a T (p+unit x) n + active a T p (n+unit x) := by
  unfold append active
  rw [add_right_comm p (unit a),add_right_comm n (unit a)]
  abel

omit [Fintype I] in
theorem close_append (a x : I) (T : Table I) (p n : I → ℕ) :
    close a T (p+unit x) n + close a T p (n+unit x) =
      close a (append x T) p n + if x = a then (2:ℝ) • T p n else 0 := by
  ext r
  have hp := release_add a x (fun u => T u n r) p
  have hn := release_add a x (fun v => T p v r) n
  simp only [release] at hp hn
  simp only [close,append,active,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,unit,hp,hn]
  split <;> simp <;> ring

theorem tap_apply (w : I → ℝ) (T : Table I) (p n : I → ℕ) :
    tap w T p n = ∑ x, w x • active x T p n := by
  simp only [tap,Finset.sum_apply,Pi.smul_apply,append]

theorem active_tap (w : I → ℝ) (T : Table I) (a : I) (p n : I → ℕ) :
    active a (tap w T) p n =
      ∑ x, w x • (active a T (p+unit x) n + active a T p (n+unit x)) := by
  simp_rw [← active_append]
  simp only [active,tap_apply,smul_add,Finset.sum_add_distrib,append]

theorem close_tap (w : I → ℝ) (T : Table I) (a : I) (p n : I → ℕ) :
    (∑ x, w x • (close a T (p+unit x) n + close a T p (n+unit x))) =
      close a (tap w T) p n + (2*w a) • T p n := by
  simp_rw [close_append,smul_add,Finset.sum_add_distrib]
  congr 1
  · simp only [close,tap_apply,Finset.smul_sum,smul_add,Finset.sum_add_distrib,append]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => smul_comm ..)
      (Finset.sum_congr rfl fun _ _ => smul_comm ..)
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),ite_eq_left rfl,smul_smul,mul_comm]
    exact fun x _ hx => by rw [ite_eq_right hx,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
