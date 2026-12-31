module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Convolution

/-! A bounded triangular perturbation of a summable sequence of
operator powers still has summable powers. The filtration is given
by powers of one nilpotent operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "End" => (E →L[ℝ] E)

def right (B : End) : End →L[ℝ] End := (ContinuousLinearMap.compL ℝ E E E).flip B

theorem right_pow (B : End) (k : ℕ) (A : End) : (right B ^ k) A = A * B^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,mul_one]
  | succ k ih =>
    rw [pow_succ' (right B),pow_succ B,← mul_assoc]
    exact congrArg (right B) ih

theorem right_series {B : End} (h : Summable fun k : ℕ => ‖B^k‖) :
    Summable fun k : ℕ => ‖right B ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg (right B ^ k)) (fun k => ?_) h
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (B^k)) (fun A => ?_)
  rw [right_pow,mul_comm ‖B^k‖]
  exact norm_mul_le _ _

theorem step {A B P Q : End} (h : Summable fun k : ℕ => ‖B^k‖)
    (he : A * P = P * B + Q)
    (hq : Summable fun k : ℕ => ‖A^k * Q‖) :
    Summable fun k : ℕ => ‖A^k * P‖ := by
  have hs : Small (⊥ : Submodule ℝ End)
      (fun k : ℕ => A^(k+1) * P - right B (A^k * P)) := by
    refine ⟨fun k => A^k * Q,hq,fun k => ?_⟩
    change A^(k+1) * P - A^k * P * B - A^k * Q ∈ (⊥ : Submodule ℝ End)
    rw [pow_succ,mul_assoc,he,mul_add,← mul_assoc,add_sub_cancel_left,sub_self]
    exact Submodule.zero_mem _
  have hn (v : End) (hv : v ∈ (⊥ : Submodule ℝ End)) :
      right B v ∈ (⊥ : Submodule ℝ End) := by simp_all only [Submodule.mem_bot,map_zero]
  obtain ⟨y,hy,ht⟩ := small_of_forced (right B) ⊥ (fun k : ℕ => A^k * P)
    (right_series h) hn hs
  exact hy.congr (fun k => congrArg norm (sub_eq_zero.mp (show A^k * P - y k = 0 from ht k)).symm)

theorem triangular {A B D T : End} {n : ℕ} (h : Summable fun k : ℕ => ‖B^k‖)
    (ht : T^n = 0) (hc : Commute T A) (he : A = B + T * D) :
    Summable fun k : ℕ => ‖A^k‖ := by
  have hi (p : ℕ) : Summable (fun k : ℕ => ‖A^k * T^(n-p)‖) := by
    induction p with
    | zero => simp [ht]
    | succ p ih =>
      by_cases hp : p < n
      · have hb : A * T^(n-(p+1)) = T^(n-(p+1)) * B + T^(n-p) * D := by
          rw [← (hc.pow_left (n-(p+1))).eq,he,mul_add,← mul_assoc,
            ← pow_succ,show n-(p+1)+1 = n-p by omega]
        refine step h hb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (ih.mul_right ‖D‖))
        rw [← mul_assoc]
        exact norm_mul_le _ _
      rw [show n-(p+1) = n-p by omega]
      exact ih
  simpa using hi n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power
end
