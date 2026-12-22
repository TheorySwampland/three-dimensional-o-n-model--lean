module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Label

/-! The matching recurrence along the adaptive steps. Store the
error in the recurrence itself so that its third-order remainder can
be estimated before passing to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I]

def keep (i : I) (z : Vec I) : Vec I := fun S => if i ∈ S then z S else 0

def residual (b : I → ℂ) (Q : I → I → ℂ) (z : Vec I) (i : I) : Vec I :=
  keep i z - b i • cut i z - diff (Q i) (cut i z)

theorem residual_zero (h : I → ℂ) (i : I) : residual h 0 (product h) i = 0 := by
  funext S
  simp only [residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diff,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,sub_zero,keep,cut]
  split
  · next hi =>
    exact sub_eq_zero.mpr (Finset.mul_prod_erase S h hi).symm
  rw [mul_zero,sub_zero]

theorem diff_sub (d : I → ℂ) (z u : Vec I) :
    diff d (z-u) = diff d z - diff d u := by
  funext S
  simp only [diff,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem diff_change (d e : I → ℂ) (z : Vec I) (a : ℂ) :
    diff (d-a • e) z = diff d z - a • diff e z := by
  funext S
  simp only [diff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]

theorem keep_diff (i : I) (d : I → ℂ) (z : Vec I) :
    keep i (diff d z) = diff d (keep i z) + d i • cut i z := by
  funext S
  by_cases hi : i ∈ S
  · have he : diff d (keep i z) S = ∑ j ∈ S.erase i, d j * z (S.erase j) := by
      rw [diff,← Finset.sum_erase_add _ _ hi]
      simp only [keep,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,ite_false,
        mul_zero,add_zero]
      exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left ⟨(Finset.mem_erase.mp hj).1.symm,hi⟩]
    rw [keep,ite_eq_left hi,Pi.add_apply,he,Pi.smul_apply,smul_eq_mul,cut_in hi,diff,
      Finset.sum_erase_add _ _ hi]
  simp [keep,cut,diff,hi]

theorem residual_out (b : I → ℂ) (Q : I → I → ℂ) (z : Vec I) {i : I} {S : Finset I}
    (hi : i ∉ S) : residual b Q z i S = 0 := by
  simp [residual,← cut_diff,keep,cut,hi]

structure Branch (I : Type) where
  b : I → ℂ
  Q : I → I → ℂ
  z : Vec I

namespace Branch
variable (p : Branch I)

def start (h : I → ℂ) : Branch I := ⟨h,0,product h⟩

def step (v : I → ℂ) (t : ℂ) : Branch I where
  b := p.b + t • v
  Q i := p.Q i - (t^2*v i) • v
  z := p.z + t • diff v p.z

def error (i : I) : Vec I := residual p.b p.Q p.z i

theorem error_start (h : I → ℂ) (i : I) : (start h).error i = 0 :=
  residual_zero h i

theorem error_step (v : I → ℂ) (t : ℂ) (i : I) :
    (p.step v t).error i =
      p.error i + t • diff v (p.error i) +
        (t^3*v i) • diff v (diff v (cut i p.z)) := by
  have hc : cut i (p.z+t • diff v p.z) = cut i p.z + t • diff v (cut i p.z) := by
    rw [← cut_diff]
    funext S
    by_cases hi : i ∈ S <;> simp [cut,hi]
  have hk : keep i (p.z+t • diff v p.z) =
      keep i p.z + t • (diff v (keep i p.z) + v i • cut i p.z) := by
    rw [← keep_diff]
    funext S
    by_cases hi : i ∈ S <;> simp [keep,hi]
  simp only [error,residual,step,hc,hk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diff_change,
    diff_add,diff_smul,diff_sub]
  rw [diff_comm (p.Q i) v]
  funext S
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Branch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
