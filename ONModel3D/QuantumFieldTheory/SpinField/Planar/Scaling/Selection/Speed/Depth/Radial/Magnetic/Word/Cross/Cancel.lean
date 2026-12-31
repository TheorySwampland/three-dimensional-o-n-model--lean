module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Pay

/-! Remove one or more candidate gaps by inclusion and
exclusion. The empty deletion is determined by the nonempty
ones before making any choice of a separating gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction testNorm)
open WordJet.Shield
open PowerSeries Finset
open scoped Classical

variable {Ω B : Type} [Fintype Ω]
    (q : Ω → ℝ) (b : Ω → B) (F : Ω → Direction) (m H : Ω → ℝ)

variable {I : Type} {S : Finset I} {E : I → Ω → Direction} {k : ℕ}

set_option maxHeartbeats 600000 in
theorem cancel (hk : k < S.card) (he : ∀ i ∈ S, ∀ x, constantCoeff (E i x) = 1) :
    ∑ J ∈ S.powerset, (-1:ℝ)^J.card *
      coeff k (determinant q b (WordJet.Shield.weight S E F J) m H) = 0 := by
  have h (g : Ω → Ω → ℝ) :
      ∑ J ∈ S.powerset, (-1:ℝ)^J.card *
        coeff k (joint univ q b (fun x y => C (g x y) *
          (WordJet.Shield.weight S E F J x * WordJet.Shield.weight S E F J y))) = 0 := by
    simp only [joint_coeff,total,coeff_C_mul,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun x hx => ?_
    rw [sum_comm]
    refine sum_eq_zero fun y hy => ?_
    simp only [mul_left_comm ((-1:ℝ)^_),← mul_sum,
      cancel_pair hk (fun i hi z _ => he i hi z) hx hy F,mul_zero]
  simp only [determinant,map_sub,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr ((h fun x y => m x * H y).trans (h fun _ y => m y * H y).symm)

theorem bound (hk : k < S.card) (he : ∀ i ∈ S, ∀ x, constantCoeff (E i x) = 1)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ J ⊆ S, J.Nonempty → |coeff k (determinant q b (WordJet.Shield.weight S E F J) m H)| ≤ a) :
    |coeff k (determinant q b (WordJet.Shield.weight S E F ∅) m H)| ≤ 2^S.card * a := by
  have hc := cancel q b F m H hk he
  rw [← add_sum_erase _ _ (empty_mem_powerset S),card_empty,pow_zero,one_mul] at hc
  rw [eq_neg_of_add_eq_zero_left hc,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ a ?_).trans ?_)
  · intro J hJ
    obtain ⟨hn,hu⟩ := mem_erase.mp hJ
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h J (mem_powerset.mp hu) (ne_empty_iff_nonempty.mp hn)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ha
  simpa only [card_powerset,Nat.cast_pow,Nat.cast_ofNat] using
    Nat.cast_le (α := ℝ) |>.mpr (show (S.powerset.erase ∅).card ≤ S.powerset.card from card_erase_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
