module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Open

/-! Write the disclosed leg as the two-endpoint operator between windows. The remaining reading is evaluated at the radii left by that path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Sector
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {f h : I → ℝ} {A B : List (I → ℝ)} {p n : I → ℕ} {F : (I → ℝ) → ℝ}

theorem mix_lift (hq : 0 ≤ q) (hf : 0 ≤ f) (hh : 0 ≤ h) (hc : Continuous F) (hn : ∀ r, 0 ≤ F r) :
    act (mix g f h) (lift g F) q = Z g q * ENNReal.ofReal
      (∑ i, f i * ∑ b, h b * ∫ t, F (t 0) ∂Marked.law g q i b) := by
  have hi (i b : I) : 0 ≤ ∫ t, F (t 0) ∂Marked.law g q i b := integral_nonneg fun _ => hn _
  have hs (i : I) : 0 ≤ ∑ b, h b * ∫ t, F (t 0) ∂Marked.law g q i b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hh b) (hi i b)
  rw [mix_apply,ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hf i) (hs i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (hf i),ENNReal.ofReal_sum_of_nonneg fun b _ =>
    mul_nonneg (hh b) (hi i b),mul_left_comm]
  refine congrArg (ENNReal.ofReal (f i) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [law_act g hq i b hc hn,ENNReal.ofReal_mul (hh b),mul_left_comm]

omit [Fintype I] [DecidableEq I] in
theorem getD_nonneg (hB : ∀ f ∈ B, 0 ≤ f) (j : ℕ) : 0 ≤ B.getD j 0 := by
  rcases lt_or_ge j B.length with h|h
  · rw [List.getD_eq_getElem _ _ h]
    exact hB _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]

/-- The leg in the window f closes in a window of B or on one of the legs in n. -/
theorem open_leg (hq : 0 ≤ q) (hf : 0 ≤ f) (hA : ∀ f ∈ A, 0 ≤ f) (hB : ∀ f ∈ B, 0 ≤ f)
    (p n : I → ℕ) :
    lift g (signed g (f :: A) B p n) q =
      (∑ j ∈ Finset.range B.length,
        act (mix g f (B.getD j 0)) (lift g (signed g A (B.eraseIdx j) p n)) q) +
      ∑ b, (n b : ℝ≥0∞) *
        act (mix g f (Pi.single b 1)) (lift g (signed g A B p (n - Pi.single b 1))) q := by
  have he (j : ℕ) : ∀ f ∈ B.eraseIdx j, 0 ≤ f := fun f hf => hB f (List.mem_of_mem_eraseIdx hf)
  let R (F : (I → ℝ) → ℝ) (h : I → ℝ) :=
    ∑ i, f i * ∑ b, h b * ∫ t, F (t 0) ∂Marked.law g q i b
  have hR {F : (I → ℝ) → ℝ} {h : I → ℝ} (hF : ∀ r, 0 ≤ F r) (hh : 0 ≤ h) : 0 ≤ R F h :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (Finset.sum_nonneg fun b _ =>
      mul_nonneg (hh b) (integral_nonneg fun _ => hF _))
  have ha (j : ℕ) : 0 ≤ R (signed g A (B.eraseIdx j) p n) (B.getD j 0) :=
    hR (signed_nonneg hA (he j) p n) (getD_nonneg hB j)
  have hu (b : I) : (0 : I → ℝ) ≤ Pi.single b 1 := Pi.single_nonneg.mpr zero_le_one
  have hb (b : I) : 0 ≤ R (signed g A B p (n - Pi.single b 1)) (Pi.single b 1) :=
    hR (signed_nonneg hA hB _ _) (hu b)
  have hs : signed g (f :: A) B p n q =
      (∑ j ∈ Finset.range B.length, R (signed g A (B.eraseIdx j) p n) (B.getD j 0)) +
      ∑ b, (n b : ℝ) * R (signed g A B p (n - Pi.single b 1)) (Pi.single b 1) := by
    rw [signed_follow g hq]
    simp only [Finset.sum_add_distrib,mul_add]
    congr 1
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
      rw [Finset.sum_comm,Finset.mul_sum]
    · simp only [R,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun j _ hj => by
        rw [Pi.single_eq_of_ne hj,zero_mul,mul_zero,mul_zero],Pi.single_eq_same,one_mul,mul_left_comm]
  rw [lift,hs,ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => ha j)
    (Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _) (hb b)),mul_add,
    ENNReal.ofReal_sum_of_nonneg fun j _ => ha j,ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (Nat.cast_nonneg _) (hb b),Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => (mix_lift g hq hf (getD_nonneg hB j)
      (continuous_signed ..) (signed_nonneg hA (he j) p n)).symm
  · exact Finset.sum_congr rfl fun b _ => by
      rw [mix_lift g hq hf (hu b) (continuous_signed ..) (signed_nonneg hA hB _ _),
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
