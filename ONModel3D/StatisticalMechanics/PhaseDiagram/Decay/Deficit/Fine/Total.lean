module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Part

/-! The geometric sum over all diameter classes and choices of displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} [DecidableEq ι] [Fintype ι] {R n k : ℕ} {b ρ : ℝ}
  {D T U : Finset ι} {z : ι → Site} {d : ι → ℕ} {f : (ι → Site) → ℝ}

def parts (R : ℕ) (D : Finset ι) := (D.powerset ×ˢ D.powerset) ×ˢ range (Nat.log 2 R + 1)

omit [Fintype ι] in
theorem cover_parts {x : ι → Site} (hx : Narrow (2*R) x)
    (hd : ∀ i ∈ D, d i ≤ R) (hz : ∀ i ∈ D, ∀ c, |z i c| ≤ (d i:ℤ)) :
    |mixed D f x z| ≤ ∑ w ∈ parts R D, part R w.2 D w.1.1 w.1.2 d z f x := by
  obtain ⟨T,U,he⟩ := exists_end D x hz f
  have hn := narrow_shift (U := U) hx (Nat.cast_nonneg R) (z := z) fun i hi c => by
    have h := (mem_sdiff.mp (he.used hi)).1
    exact_mod_cast (hz i h c).trans (Int.ofNat_le.mpr (hd i h))
  obtain ⟨k,hk⟩ := exists_slice (R := R) (x := shifted x z U) fun a b c =>
    (hn a b c).trans (by linarith)
  have hm : ((T,U),k) ∈ parts R D := mem_product.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr he.rest,mem_powerset.mpr (he.used.trans sdiff_subset)⟩,
      mem_range.mpr (Nat.lt_succ_of_le hk.index)⟩
  exact le_trans (le_of_eq (by rw [part,ite_eq_left ⟨he,hk⟩]))
    (single_le_sum (f := fun w => part R w.2 D w.1.1 w.1.2 d z f x) (fun _ _ => part_nonneg _) hm)

omit [DecidableEq ι] in
theorem total_price (hn : 72 ≤ (n:ℝ)) (hr : 1 ≤ Fintype.card ι) :
    ∑ w ∈ parts R D, √125 * allot n (Fintype.card ι) (2^w.2) R D d ≤
      (n:ℝ)^(3165*Fintype.card ι) * rate D R d (1/32000000) := by
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hp := rate_nonneg (D := D) (d := d) (θ := 1/32000000) (Nat.cast_nonneg R)
  have hs : √125 ≤ 12 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hc : (#(D.powerset ×ˢ D.powerset):ℝ) ≤ (n:ℝ)^Fintype.card ι * (n:ℝ)^Fintype.card ι := by
    rw [card_product,card_powerset]
    push_cast
    have h₂ : (2:ℝ)^#D ≤ (n:ℝ)^Fintype.card ι := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_univ D)).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    exact mul_self_le_mul_self (by positivity) h₂
  rw [parts,sum_product]
  simp only [sum_const,nsmul_eq_mul]
  simp only [allot, ← mul_sum]
  refine (mul_le_mul hc (mul_le_mul hs (mul_le_mul_of_nonneg_left (geometric_half _)
    (by positivity)) (by positivity) (by norm_num)) (by positivity) (by positivity)).trans ?_
  have ht : 12 * (4:ℝ) ≤ (n:ℝ)^Fintype.card ι :=
    (by linarith : 12*(4:ℝ) ≤ n).trans (le_self_pow₀ hn₁ (by omega))
  rw [show 3165 * Fintype.card ι = Fintype.card ι + Fintype.card ι +
    (Fintype.card ι + 3162 * Fintype.card ι) by ring, pow_add, pow_add, pow_add]
  linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤
    (n:ℝ)^Fintype.card ι * (n:ℝ)^Fintype.card ι * (n:ℝ)^(3162*Fintype.card ι) *
    rate D R d (1/32000000))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
