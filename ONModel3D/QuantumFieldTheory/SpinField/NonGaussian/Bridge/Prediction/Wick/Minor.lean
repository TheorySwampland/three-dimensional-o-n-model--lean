module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Branch

/-! Expand the two-color matching difference at its first vertex.
The remaining minor is evaluated with this vertex deleted, which
implements the simple-path cancellation recursively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I]

def minor (z : Vec I) (e : I → ℂ) (i : I) (S : Finset I) :=
  z S * cut i (diff e z) S - cut i z S * diff e z S

def determinant (z : Vec I) (d e : I → ℂ) (S : Finset I) :=
  z S * diff d (diff e z) S - diff d z S * diff e z S

theorem determinant_eq (z : Vec I) (d e : I → ℂ) (S : Finset I) :
    determinant z d e S = ∑ i ∈ S, d i * minor z e i S := by
  unfold determinant
  change z S * (∑ i ∈ S, d i * diff e z (S.erase i)) -
    (∑ i ∈ S, d i * z (S.erase i)) * diff e z S = _
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [minor,cut_in hi,cut_in hi]
  ring

theorem minor_out (z : Vec I) (e : I → ℂ) {i : I} {S : Finset I} (hi : i ∉ S) :
    minor z e i S = 0 := by rw [minor,cut_out hi,cut_out hi,zero_mul,mul_zero,sub_zero]

namespace Branch
variable (p : Branch I) {S : Finset I} {i : I}

theorem expand (hi : i ∈ S) :
    p.z S = p.b i * p.z (S.erase i) + diff (p.Q i) p.z (S.erase i) + p.error i S := by
  simp only [error,residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← cut_diff,cut_in hi,
    keep,ite_eq_left hi]
  ring

theorem expand_diff (e : I → ℂ) (hi : i ∈ S) :
    diff e p.z S = p.b i * diff e p.z (S.erase i) + diff (p.Q i) (diff e p.z) (S.erase i) +
      diff e (p.error i) S + e i * p.z (S.erase i) := by
  have he := congrFun (keep_diff i e p.z) S
  rw [keep,ite_eq_left hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cut_in hi] at he
  rw [he,error,residual,diff_sub,diff_sub,diff_smul,diff_comm e (p.Q i),← cut_diff]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← cut_diff,cut_in hi]
  ring

theorem minor_step (e : I → ℂ) (hi : i ∈ S) :
    minor p.z e i S = - e i * p.z (S.erase i)^2 -
      (∑ j ∈ S.erase i, p.Q i j * minor p.z e j (S.erase i)) +
      p.error i S * diff e p.z (S.erase i) - p.z (S.erase i) * diff e (p.error i) S := by
  rw [← determinant_eq,determinant,minor,cut_in hi,cut_in hi,p.expand hi,p.expand_diff e hi]
  ring

end Branch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
