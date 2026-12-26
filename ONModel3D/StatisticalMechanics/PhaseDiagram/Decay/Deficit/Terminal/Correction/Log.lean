module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Delta

/-! The logarithm of the Appell means recovers the difference of cumulants. Through
order three all positions of the distinguished slot cost just one width factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset Table.Partition

variable {J V Ω : Type} [Fintype J] [DecidableEq J] {X : J → Finset V}
    {K : Family J V} {w : J → ℝ} {E H : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ}

theorem rect_mul (X : J → Finset V) (c : ℝ) (F : (J → V) → ℝ) :
    rect X (fun x => c*F x) = |c| * rect X F := by
  unfold rect
  simp only [mul_pow,← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem rect_neg (X : J → Finset V) (F : (J → V) → ℝ) :
    rect X (fun x => -F x) = rect X F := by simp [rect]

theorem rect_sub (X : J → Finset V) (F G : (J → V) → ℝ) :
    rect X (fun x => F x - G x) ≤ rect X F + rect X G := by
  simp_rw [sub_eq_add_neg]
  rw [← rect_neg X G,rect_size,rect_size,rect_size]
  exact size_add _ _

theorem rect_partition (X : J → Finset V) (K : Family J V)
    (π : Finpartition (univ : Finset J)) :
    rect X (fun x => ∏ B ∈ π.parts, K B (fun i => x i.val)) =
      ∏ B ∈ π.parts, amount X K B := by
  let e : (Σ B : ↥π.parts, ↥B.val) ≃ J :=
    π.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv mem_univ)
  have he (x : J → V) : (∏ B ∈ π.parts, K B (fun i => x i.val)) =
      ∏ B : ↥π.parts, K B.val fun i => x (e ⟨B,i⟩) :=
    (prod_coe_sort π.parts (fun B => K B fun i => x i.val)).symm
  simp_rw [he]
  rw [← prod_coe_sort π.parts (amount X K)]
  exact rect_tensor e X (fun B => K B.val)

theorem rect_loga (h₃ : Fintype.card J ≤ 3) (hw : ∀ i, 0 ≤ w i)
    (hK : ∀ B, B.Nonempty → amount X K B ≤ ∏ i ∈ B, w i) :
    rect X (fun x => loga (coefficients K x) univ) ≤ 162 * ∏ i, w i := by
  let s : Finset J := univ
  let c (π : Finpartition s) := (-1:ℝ)^(#π.parts-1) * ((#π.parts-1).factorial:ℝ)
  have hc (π) : |c π| ≤ 6 := by
    have h₁ : #π.parts - 1 ≤ 3 :=
      (Nat.sub_le _ _).trans (π.card_parts_le_card.trans (by simpa [s] using h₃))
    simp only [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    exact_mod_cast (Nat.factorial_le h₁).trans (by decide : (3:ℕ).factorial ≤ 6)
  have h₁ (π : Finpartition s) : rect X (fun x => c π *
      ∏ B ∈ π.parts, K B fun i => x i.val) ≤ 6 * ∏ i, w i := by
    rw [rect_mul,rect_partition]
    refine mul_le_mul (hc π) ?_ (prod_nonneg fun _ _ => amount_nonneg _ _ _) (by norm_num)
    rw [← prod_part π w]
    exact prod_le_prod₀ (fun _ _ => amount_nonneg _ _ _)
      fun B hb => hK B (π.nonempty_of_mem_parts hb)
  have h₂ : (Fintype.card (Finpartition s):ℝ) ≤ 27 := by
    have hh : #s ≤ 3 := by simpa [s] using h₃
    refine (card_partition_le _).trans ?_
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hh : (#s:ℝ) ≤ (3:ℕ)) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ (3:ℕ)) hh).trans_eq (by norm_num))
  refine (rect_triangle (univ : Finset (Finpartition s)) X (fun π x =>
    c π * ∏ B ∈ π.parts, K B fun i => x i.val)).trans
    ((sum_le_sum (fun π _ => h₁ π)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (prod_nonneg fun _ _ => hw _)

theorem relative [Nonempty J] (hH : LinearOn H Q) (h₁ : H (fun _ => 1) = 1) (x : J → V) :
    Tensor.joint H Q x - Tensor.joint E Q x =
      loga (coefficients (J := J) (fun _ y => H (Tensor.appell E Q y)) x) univ := by
  let f := fun i => Q (x i)
  have he : coefficients (J := J) (fun _ y => H (Tensor.appell E Q y)) x =
      expo (cumul H f - cumul E f) := by
    ext B
    rw [coefficients,← mean_change (hH _ x) h₁]
    exact congrArg H (funext fun ω => (appell_block E Q x B ω).symm)
  rw [he,loga_expo _ univ_nonempty]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
