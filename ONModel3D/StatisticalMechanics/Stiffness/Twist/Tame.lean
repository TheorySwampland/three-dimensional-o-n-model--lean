module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Summation

/-! A reflection positive kernel with a bounded quadratic form decays like the
inverse cube of the distance. Its increment along a lattice direction decays
with one more power of the level, uniformly over all labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

namespace IsPositive

variable {L : Type} {G : L → L → Site → ℝ} {R : Dir → L → L} {A : ℝ}

theorem one_le_decayConst : 1 ≤ decayConst := by norm_num [decayConst]

private theorem upper_value (h : IsPositive G R A) (v : Dir) (l m : L) {z : Site}
    (hz : 0 ≤ level v z) : |G l m z| * (1 + |(level v z : ℝ)|)^3 ≤ 64 * decayConst * A := by
  have hA := h.nonneg
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le hz
  have hc : |(level v z : ℝ)| = t := by rw [ht]; simp
  rw [hc]
  by_cases h4 : t < 4
  · have h1 : (1 + (t:ℝ))^3 ≤ 64 := by
      have : (t:ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
      calc
        _ ≤ (1 + (3:ℝ))^3 := by gcongr
        _ = 64 := by norm_num
    have h2 := mul_le_mul (h.abs_le l m z) h1 (by positivity) hA
    have h3 := mul_le_mul_of_nonneg_right one_le_decayConst hA
    linarith only [h2, h3]
  · obtain ⟨p,hp⟩ : ∃ p, p = t / 2 := ⟨_,rfl⟩
    have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h1 := h.value_le (l := l) (m := m) (show 2 ≤ p by omega)
      (show 2 * (p:ℤ) ≤ level v z by omega) (h.axial_decay p (by omega) v)
    rw [le_div_iff₀ (pow_pos hp0 3)] at h1
    have h2 : 1 + (t:ℝ) ≤ 4 * p := by exact_mod_cast (by omega : 1 + t ≤ 4 * p)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 3)
      (abs_nonneg (G l m z))
    linarith only [h1, h3]

theorem value_decay (h : IsPositive G R A) (v : Dir) (l m : L) (z : Site) :
    |G l m z| * (1 + |(level v z : ℝ)|)^3 ≤ 64 * decayConst * A := by
  rcases le_total 0 (level v z) with hz | hz
  · exact h.upper_value v l m hz
  · have := h.upper_value v m l (z := -z) (by rw [level_neg]; omega)
    rwa [← h.symm, level_neg, Int.cast_neg, abs_neg] at this

private theorem upper_step (h : IsPositive G R A) (v : Dir) (l m : L) {z : Site}
    (hz : 0 ≤ level v z) :
    |G l m (z + vec v) - G l m z| * (1 + |(level v z : ℝ)|)^4 ≤ 8192 * decayConst * A := by
  have hA := h.nonneg
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le hz
  have hc : |(level v z : ℝ)| = t := by rw [ht]; simp
  rw [hc]
  by_cases h8 : t < 8
  · have h1 : (1 + (t:ℝ))^4 ≤ 4096 := by
      have : (t:ℝ) ≤ 7 := by exact_mod_cast (by omega : t ≤ 7)
      calc
        _ ≤ (1 + (7:ℝ))^4 := by gcongr
        _ = 4096 := by norm_num
    have h0 : |G l m (z + vec v) - G l m z| ≤ 2 * A := by
      have := abs_sub (G l m (z + vec v)) (G l m z)
      linarith only [this, h.abs_le l m z, h.abs_le l m (z + vec v)]
    have h2 := mul_le_mul h0 h1 (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right one_le_decayConst hA
    linarith only [h2, h3]
  · obtain ⟨p,hp⟩ : ∃ p, p = t / 4 := ⟨_,rfl⟩
    have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h1 := h.step_le (l := l) (m := m) (i := p) (k := p) (show 2 ≤ p by omega)
      (show 2 * ((p+p : ℕ):ℤ) ≤ level v z by omega) (h.axial_decay p (by omega) v)
    rw [le_div_iff₀ (pow_pos hp0 3)] at h1
    have h2 : 1 + (t:ℝ) ≤ 8 * p := by exact_mod_cast (by omega : 1 + t ≤ 8 * p)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 4)
      (abs_nonneg (G l m (z + vec v) - G l m z))
    have h4 : 0 ≤ |G l m (z + vec v) - G l m z| * (p:ℝ)^3 := by positivity
    have h5 : 0 ≤ decayConst * A := mul_nonneg (zero_le_one.trans one_le_decayConst) hA
    linarith only [h1, h3, h4, h5]

theorem step_decay (h : IsPositive G R A) (v : Dir) (l m : L) (z : Site) :
    |G l m (z + vec v) - G l m z| * (1 + |(level v z : ℝ)|)^4 ≤ 131072 * decayConst * A := by
  have hA := h.nonneg
  have hD : 0 ≤ decayConst * A := mul_nonneg (zero_le_one.trans one_le_decayConst) hA
  rcases le_total 0 (level v z) with hz | hz
  · exact (h.upper_step v l m hz).trans (by linarith only [hD])
  by_cases hs : -3 < level v z
  · have h0 : |G l m (z + vec v) - G l m z| ≤ 2 * A := by
      have := abs_sub (G l m (z + vec v)) (G l m z)
      linarith only [this, h.abs_le l m z, h.abs_le l m (z + vec v)]
    have h1 : |(level v z : ℝ)| ≤ 2 := by
      rw [← Int.cast_abs]
      exact_mod_cast _root_.abs_le.mpr ⟨by omega, by omega⟩
    have h2 : (1 + |(level v z : ℝ)|)^4 ≤ 81 := by
      calc
        _ ≤ (1 + (2:ℝ))^4 := by gcongr
        _ = 81 := by norm_num
    have h3 := mul_le_mul h0 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right one_le_decayConst hA
    linarith only [h3, h4, hD]
  · have h1 := h.upper_step v m l (z := -(z + vec v)) (by
      rw [level_neg, level_add, level_vec]
      omega)
    rw [← h.symm, neg_add_rev, neg_add_cancel_comm, ← h.symm, abs_sub_comm] at h1
    have h2 : 1 + |(level v z : ℝ)| ≤ 2 * (1 + |(level v (-vec v + -z) : ℝ)|) := by
      rw [level_add, level_neg, level_neg, level_vec, ← Int.cast_abs, ← Int.cast_abs,
        abs_of_nonpos hz, abs_of_nonneg (by omega)]
      push_cast
      have : (level v z : ℝ) ≤ -3 := by exact_mod_cast not_lt.mp hs
      linarith only [this]
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 4)
      (abs_nonneg (G l m (z + vec v) - G l m z))
    linarith only [h1, h3]

/-- Every entry of the kernel satisfies the hypotheses of the summation by parts. -/
theorem isTame (h : IsPositive G R A) (l m : L) : IsTame (G l m) (131072 * decayConst * A) := by
  refine ⟨fun z => ?_, fun v z => h.step_decay v l m z⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun i => ‖z i‖₊)
  have hz : ‖z‖ = |(z i : ℝ)| := by rw [Pi.norm_def, hi, coe_nnNorm, Int.norm_eq_abs]
  have hw : weight z ≤ 1 + |(level (i,i) z : ℝ)| := by
    rw [weight, hz, level, Int.cast_add, ← two_mul, abs_mul, abs_two]
    linarith only [abs_nonneg (z i : ℝ)]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_pos z).le hw 3)
    (abs_nonneg (G l m z))
  have hD : 0 ≤ decayConst * A := mul_nonneg (zero_le_one.trans one_le_decayConst) h.nonneg
  linarith only [h1, h.value_decay (i,i) l m z, hD]

end IsPositive

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
