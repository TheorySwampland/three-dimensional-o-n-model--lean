module

public import NonzeroQFT.InsertionRowSum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Finite sums for the two choices of insertion weights in
os/angular.md (5). The exponent never includes a self-pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {I : Type} [Fintype I] [DecidableEq I] {R : Finset I}
  {m k : ℕ} {D L : ℝ} {K : I → I → ℝ}

def offDiagonal (d : I → ℝ) (K : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, d i * d j * K i j

def chainWeight (R : Finset I) (m : ℕ) (D : ℝ) (i : I) : ℝ :=
  if i ∈ R then (Real.sqrt D)⁻¹ else ((m:ℝ)+1)⁻¹

omit [Fintype I] in
theorem chainWeight_pos (R : Finset I) (m : ℕ) (hD : 1 ≤ D) (i : I) :
    0 < chainWeight R m D i := by
  have := zero_lt_one.trans_le hD
  unfold chainWeight
  split <;> positivity

omit [Fintype I] in
theorem chainWeight_le (R : Finset I) (m : ℕ) (hD : 1 ≤ D) (i : I) :
    chainWeight R m D i ≤ 1 := by
  unfold chainWeight
  split
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hD)
  · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg m))

theorem chainWeight_product (hR : R.card = 2*m) (hE : Rᶜ.card = 2*k) (hD : 1 ≤ D) :
    (∏ i, chainWeight R m D i)⁻¹ = D^m * ((m:ℝ)+1)^(2*k) := by
  rw [← Finset.prod_mul_prod_compl R, mul_inv,← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib]
  have h₁ (i) (hi : i ∈ R) : (chainWeight R m D i)⁻¹ = Real.sqrt D := by
    simp [chainWeight,hi]
  have h₂ (i) (hi : i ∈ Rᶜ) : (chainWeight R m D i)⁻¹ = (m:ℝ)+1 := by
    simp [chainWeight,Finset.mem_compl.mp hi]
  rw [Finset.prod_congr rfl h₁,Finset.prod_congr rfl h₂,Finset.prod_const,
    Finset.prod_const,hR,hE,pow_mul,Real.sq_sqrt (zero_le_one.trans hD)]

theorem sum_erase_split (R : Finset I) (i : I) (f : I → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j =
      ∑ j ∈ R.erase i, f j + ∑ j ∈ Rᶜ.erase i, f j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),← Finset.sum_add_sum_compl R]
  by_cases hi : i ∈ R
  · rw [Finset.sum_erase_eq_sub hi,Finset.erase_eq_of_notMem (by simpa using hi : i ∉ Rᶜ)]
    ring
  · rw [Finset.erase_eq_of_notMem hi,Finset.sum_erase_eq_sub (Finset.mem_compl.mpr hi)]
    ring

omit [Fintype I] in
private theorem sum_erase_bound (S : Finset I) (i : I) (f : I → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ j ∈ S, j ≠ i → f j ≤ C) :
    ∑ j ∈ S.erase i, f j ≤ (S.card:ℝ) * C := by
  refine (Finset.sum_le_card_nsmul _ _ C (fun j hj =>
    h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.erase_subset _ _))) hC

theorem offDiagonal_chain (hR : R.card = 2*m) (hE : Rᶜ.card = 2*k)
    (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hrow : ∀ i ∈ R, ∑ j ∈ R.erase i, K i j ≤ D)
    (hend : ∀ i j, i ≠ j → (i ∉ R ∨ j ∉ R) → K i j ≤ L) :
    offDiagonal (chainWeight R m D) K ≤
      2 * (m:ℝ) + (8 * (k:ℝ) + 4 * (k:ℝ)^2) * L := by
  let d := chainWeight R m D
  let w (i j) := d i * d j * K i j
  let b := ((m:ℝ)+1)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  have hd (i) : 0 < d i := chainWeight_pos R m hD i
  have hu (i) : d i ≤ 1 := chainWeight_le R m hD i
  have hE' (i) (hi : i ∉ R) : d i = b := ite_eq_right hi
  have hcross (i j : I) (hij : i ≠ j) (he : i ∉ R ∨ j ∉ R) :
      w i j ≤ b * L := by
    refine mul_le_mul_of_nonneg_left (hend i j hij he) (mul_pos (hd i) (hd j)).le
      |>.trans (mul_le_mul_of_nonneg_right ?_ hL)
    rcases he with h | h
    · rw [hE' i h]
      exact mul_le_of_le_one_right hb (hu j)
    · rw [hE' j h]
      exact mul_le_of_le_one_left hb (hu i)
  have hlast (i : I) : ∑ j ∈ Rᶜ.erase i, w i j ≤ (Rᶜ.card:ℝ) * (b*L) :=
    sum_erase_bound _ _ _ (mul_nonneg hb hL) fun j hj hji =>
      hcross i j (Ne.symm hji) (Or.inr (Finset.mem_compl.mp hj))
  have hfirst (i : I) (hi : i ∈ R) : ∑ j ∈ R.erase i, w i j ≤ 1 := by
    have he (j : I) (hj : j ∈ R.erase i) : w i j = D⁻¹ * K i j := by
      unfold w d
      rw [chainWeight,ite_eq_left hi,chainWeight,ite_eq_left (Finset.mem_erase.mp hj).2,
        ← sq,inv_pow,Real.sq_sqrt (zero_le_one.trans hD)]
    rw [Finset.sum_congr rfl he,← Finset.mul_sum]
    have hpos := zero_lt_one.trans_le hD
    exact (mul_le_mul_of_nonneg_left (hrow i hi) (by positivity : 0 ≤ D⁻¹)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  have h₁ (i : I) (hi : i ∈ R) :
      ∑ j ∈ Finset.univ.erase i, w i j ≤ 1 + (Rᶜ.card:ℝ) * (b*L) := by
    rw [sum_erase_split R]
    exact add_le_add (hfirst i hi) (hlast i)
  have h₂ (i : I) (hi : i ∈ Rᶜ) : ∑ j ∈ Finset.univ.erase i, w i j ≤
      (R.card:ℝ) * (b*L) + (Rᶜ.card:ℝ) * (b*L) := by
    rw [sum_erase_split R]
    exact add_le_add (sum_erase_bound _ _ _ (mul_nonneg hb hL) fun j _ hji =>
      hcross i j (Ne.symm hji) (Or.inl (Finset.mem_compl.mp hi))) (hlast i)
  unfold offDiagonal
  rw [← Finset.sum_add_sum_compl R]
  refine (add_le_add (Finset.sum_le_card_nsmul _ _ _ h₁)
    (Finset.sum_le_card_nsmul _ _ _ h₂)).trans ?_
  simp only [hR,hE,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hm : (m:ℝ) * b ≤ 1 := by
    rw [show (m:ℝ)*b = (m:ℝ)/(m+1) by rfl]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hbu : b ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (k:ℝ)*L by positivity),
    mul_le_mul_of_nonneg_right hbu (show 0 ≤ (k:ℝ)^2*L by positivity)]

theorem offDiagonal_one (h : ∀ i j, i ≠ j → K i j ≤ L) :
    offDiagonal (fun _ => 1) K ≤
      (Fintype.card I:ℝ) * (((Fintype.card I - 1 : ℕ):ℝ) * L) := by
  unfold offDiagonal
  simp only [one_mul]
  rw [← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  have he := Finset.sum_le_card_nsmul (Finset.univ.erase i) (K i) L
    (fun j hj => h i j (Ne.symm (Finset.mem_erase.mp hj).1))
  simpa only [nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i)] using he

theorem exp_offDiagonal_chain (hR : R.card = 2*m) (hE : Rᶜ.card = 2*k)
    (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hrow : ∀ i ∈ R, ∑ j ∈ R.erase i, K i j ≤ D)
    (hend : ∀ i j, i ≠ j → (i ∉ R ∨ j ∉ R) → K i j ≤ L) :
    Real.exp (offDiagonal (chainWeight R m D) K) / (∏ i, chainWeight R m D i) ≤
      Real.exp ((8 * (k:ℝ) + 4 * (k:ℝ)^2) * L) * ((m:ℝ)+1)^(2*k) *
        (Real.exp 2 * D)^m := by
  refine (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (offDiagonal_chain hR hE hD hL hrow hend))
    (Finset.prod_nonneg (fun i _ => (chainWeight_pos R m hD i).le))).trans_eq ?_
  rw [div_eq_mul_inv,chainWeight_product hR hE hD,Real.exp_add,mul_comm (2:ℝ) (m:ℝ),
    Real.exp_natCast_mul,mul_pow (Real.exp 2)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
