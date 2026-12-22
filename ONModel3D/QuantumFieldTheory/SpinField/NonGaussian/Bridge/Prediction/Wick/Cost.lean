module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Energy

/-! The finite adaptive determinant bound. The simple-path cost
contains only unused diagonal masses. The additional term tends to
zero under the energy estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def modulus (d : I → ℂ) (i : I) := ‖d i‖
def diagonal (z : Vec I) (S : Finset I) := ‖z S‖^2

def fee (C : I → I → ℝ) (d e : I → ℂ) (S : Finset I) :=
  paths C (modulus d) (fun _ => 2*size e) 1 S

namespace Branch
variable (p : Branch I) {r : ℝ} {C : I → I → ℝ}

theorem errors (hr : 0 < r) (i : I) (S : Finset I) (e : I → ℂ) :
    ‖p.error i S * diff e p.z (S.erase i) - p.z (S.erase i) * diff e (p.error i) S‖ ≤
      2 * size e * (p.energy r / r) := by
  have h₁ := mul_le_mul (norm_le (p.error i) S) (norm_diff p.z e (S.erase i))
    (norm_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul (norm_le p.z (S.erase i)) (norm_diff (p.error i) e S)
    (norm_nonneg _) (Real.sqrt_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (p.mixed hr i) (size_nonneg e)]

theorem minor_bound (hr : 0 < r) (hc : ∀ i j, ‖p.Q i j‖ ≤ C i j)
    (e : I → ℂ) (S : Finset I) (i : I) :
    ‖minor p.z e i S‖ ≤ path C (modulus e) (diagonal p.z) S i +
      path C (fun _ => 2 * size e) 1 S i * (p.energy r / r) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases hi : i ∈ S
    · have hs := Finset.sum_le_sum (s := S.erase i) fun j _ =>
        mul_le_mul (hc i j) (ih _ (Finset.erase_ssubset hi) j) (norm_nonneg _)
          ((norm_nonneg _).trans (hc i j))
      rw [p.minor_step e hi,add_sub_assoc,path_in hi,path_in hi]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
        (p.errors hr i S e)).trans ?_)
      simp only [norm_mul,norm_neg,norm_pow,Pi.one_apply,
        mul_one,diagonal,modulus]
      simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,
        ← Finset.sum_mul] at hs
      linarith only [hs]
    simp only [minor_out _ _ hi,norm_zero,path_out hi,zero_mul,add_zero,le_refl]

theorem determinant_bound (hr : 0 < r) (hc : ∀ i j, ‖p.Q i j‖ ≤ C i j)
    (d e : I → ℂ) (S : Finset I) :
    ‖determinant p.z d e S‖ ≤ paths C (modulus d) (modulus e) (diagonal p.z) S +
      fee C d e S * (p.energy r / r) := by
  rw [determinant_eq,paths,fee,paths,Finset.sum_mul,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (p.minor_bound hr hc e S i) (norm_nonneg _)

end Branch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
