module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Follow

/-! Compare a fixed terminal assignment to the complete charge sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

open Bridge.Chain.Signed (seen seen_zero follow)

variable {q : I → ℝ}

private theorem single_sum (a : I) (f : I → ℝ≥0∞) :
    (∑ i, (((Pi.single a 1 : I → ℕ) i) : ℝ≥0∞) * f i) = f a := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),Pi.single_eq_same,Nat.cast_one,one_mul]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi,Nat.cast_zero,zero_mul]

private theorem one (x a : I) (hq : 0 ≤ q) :
    seen g (Pi.single x 1) (Pi.single a 1) q = act (bare g x a) (Z g) q := by
  have h := follow g hq x 0 (Pi.single a 1)
  rw [zero_add,single_sum,tsub_self,seen_zero] at h
  exact h

/-- The two labelled assignments are both retained even when the
negative endpoints coincide. -/
theorem sector (x y a b : I) (hq : 0 ≤ q) :
    Z g q * read g q (Saving.pair (x,y)) (Saving.pair (a,b)) =
      act (bare g x a) (act (bare g y b) (Z g)) q +
      act (bare g x b) (act (bare g y a) (Z g)) q := by
  let n := Saving.pair (a,b)
  let W (z : I) := act (bare g x z) (seen g (Pi.single y 1) (n-Pi.single z 1)) q
  have h := follow g hq x (Pi.single y 1) n
  rw [add_comm (Pi.single y 1)] at h
  change _ = ∑ z, ((Pi.single a 1 + Pi.single b 1 : I → ℕ) z : ℝ≥0∞) * W z at h
  simp only [Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib] at h
  rw [single_sum,single_sum] at h
  refine h.trans ?_
  have ha : n - Pi.single a 1 = Pi.single b 1 := by
    ext i
    exact Nat.add_sub_cancel_left _ _
  have hb : n - Pi.single b 1 = Pi.single a 1 := by
    ext i
    exact Nat.add_sub_cancel _ _
  unfold W
  rw [ha,hb]
  exact congrArg₂ (· + ·)
    (Marks.congr _ hq (fun r hr _ => one g y b hr))
    (Marks.congr _ hq (fun r hr _ => one g y a hr))

theorem pair_le (x y a b : I) (hq : 0 ≤ q) :
    (∑' u, ∑' v, bare g x a u * bare g y b v * move g (u++v) 1 q) ≤
      read g q (Saving.pair (x,y)) (Saving.pair (a,b)) := by
  have h := ENNReal.div_le_div_right (le_self_add.trans_eq (sector g x y a b hq).symm) (Z g q)
  rw [mul_comm (Z g q), ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q),
    act_act _ _ (measurable_Z g)] at h
  simpa only [move,mul_one,div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right] using h

/-- A coincident pair of roots carries twice the time-marked
ordinary bridge, including when the two terminals coincide. -/
theorem double (y : I) (V : I × I) :
    read g 1 (Saving.pair (y,y)) (Saving.pair V) =
      2 * ∑' w, Marked.read g 1 V.1 V.2 (fun r => ENNReal.ofReal (1-r y)) w := by
  have ht : (∑' w, Marked.read g 1 V.1 V.2 (fun r => ENNReal.ofReal (1-r y)) w) =
      act (bare g y V.1) (act (bare g y V.2) (Z g)) 1 / Z g 1 := by
    have he := marked_one g 1 y V.1 V.2 1
    simp only [Pi.one_apply,one_mul] at he
    rw [he,pair_sum g _ _ _ _ (F := 1) measurable_const,mul_one]
  have h := sector g y y V.1 V.2 (show (0 : I → ℝ) ≤ 1 from zero_le_one)
  rw [act_comm (bare g y V.2) (bare g y V.1) (measurable_Z g),← two_mul] at h
  rw [ht,← mul_div_assoc,← h,mul_comm (Z g 1),
    ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
