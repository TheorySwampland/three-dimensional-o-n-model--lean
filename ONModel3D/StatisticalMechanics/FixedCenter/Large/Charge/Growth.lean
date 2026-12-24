module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Pattern
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Family

/-! The reduced table of the chess profile. Its odd part has almost the full
mass of the constant table, and its layer norm exceeds the constant one only
by the gradient energy, continuity/smooth-charge.md, lines 108–165. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open LeeYang
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {q d M r : ℕ} [NeZero M]

/-- The imaginary angle which remains in the first structure. -/
def reducedTable (q d : ℕ) (μ : ℝ) (x : ZMod M × ZMod M) : ℝ := Pair.reduced μ (profile q d x)

theorem reducedTable_period (hq : 0 < q) (hM : 2 * q ∣ M) (μ : ℝ) (x : ZMod M × ZMod M) :
    reducedTable q d μ (x + ((q : ZMod M), 0) + ((q : ZMod M), 0)) = reducedTable q d μ x ∧
      reducedTable q d μ (x + (0, (q : ZMod M)) + (0, (q : ZMod M))) = reducedTable q d μ x := by
  unfold reducedTable
  rw [(profile_shift hq hM _).1, (profile_shift hq hM _).1, (crest_shift hM x).1,
    (profile_shift hq hM _).2, (profile_shift hq hM _).2, (crest_shift hM x).2, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem oddSection_reduced (hq : 0 < q) (hM : 2 * q ∣ M) (μ : ℝ) (x : ZMod M × ZMod M) :
    oddSection q (reducedTable q d μ) x^2 = ((μ - Pair.reduced μ (crest q d x)) / 2)^2 := by
  unfold oddSection reducedTable
  rw [(profile_shift hq hM (x + ((q : ZMod M), 0))).2, (profile_shift hq hM x).1,
    (profile_shift hq hM x).2, (crest_shift hM x).1, sub_sub_cancel]
  unfold profile
  split_ifs
  · rw [sub_zero, Pair.reduced_zero]
    ring
  · rw [sub_self, Pair.reduced_zero]
    ring

theorem sum_inner_ge (hd : 0 < d) (hM : q ∣ M) (hq : 0 < q) :
    (M:ℝ) * (1 - 2 * d / q) ≤ ∑ x : ZMod M, if ramp q d (x.val % q) = 1 then (1:ℝ) else 0 := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨s, rfl⟩ := hM
  rw [sum_val fun k => if ramp q d (k % q) = 1 then (1:ℝ) else 0,
    sum_periodic (fun p => if ramp q d p = 1 then (1:ℝ) else 0)]
  have h : (q:ℝ) - 2 * d ≤ ∑ p ∈ Finset.range q, if ramp q d p = 1 then (1:ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (Finset.Ico d (q - d)).card ≤ ((Finset.range q).filter fun p => ramp q d p = 1).card := by
      refine Finset.card_le_card fun p hp => ?_
      have hp' := Finset.mem_Ico.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ramp_eq_one hd hp'.1 (by omega)⟩
    rw [Nat.card_Ico] at hc
    have h2 : q ≤ ((Finset.range q).filter fun p => ramp q d p = 1).card + 2 * d := by omega
    have h3 : (q:ℝ) ≤ (((Finset.range q).filter fun p => ramp q d p = 1).card : ℝ) + 2 * d := by
      exact_mod_cast h2
    linarith only [h3]
  calc
    ((q * s : ℕ) : ℝ) * (1 - 2 * d / q) = s * (q - 2 * d) := by
      push_cast
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s)

/-- The odd part of the reduced table keeps the mass of the inner cells. -/
theorem sum_oddSection_ge (hq : 0 < q) (hd : 0 < d) (hdq : 4 * d ≤ q) (hM : 2 * q ∣ M) (μ : ℝ) :
    μ^2 * (M^2 * (1 - 4 * d / q)) ≤ ∑ x, oddSection q (reducedTable (M := M) q d μ) x^2 := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let w : ZMod M → ℝ := fun x => if ramp q d (x.val % q) = 1 then (1:ℝ) else 0
  have h1 (x : ZMod M × ZMod M) : μ^2 * (w x.1 * w x.2) ≤
      oddSection q (reducedTable (M := M) q d μ) x^2 := by
    rw [oddSection_reduced hq hM]
    by_cases ha : ramp q d (x.1.val % q) = 1
    · by_cases hb : ramp q d (x.2.val % q) = 1
      · have hc : crest q d x = Real.pi := by rw [crest, ha, hb, mul_one, mul_one]
        have hw : w x.1 = 1 ∧ w x.2 = 1 := ⟨ite_eq_left ha, ite_eq_left hb⟩
        rw [hw.1, hw.2, hc, Pair.reduced_pi]
        exact le_of_eq (by ring)
      · have hw : w x.2 = 0 := ite_eq_right hb
        rw [hw, mul_zero, mul_zero]
        exact sq_nonneg _
    · have hw : w x.1 = 0 := ite_eq_right ha
      rw [hw, zero_mul, mul_zero]
      exact sq_nonneg _
  have h2 := sum_inner_ge (M := M) hd ((Nat.dvd_mul_left q 2).trans hM) hq
  change _ ≤ ∑ x, w x at h2
  have h3 : (4:ℝ) * d ≤ q := by exact_mod_cast hdq
  have h4 : 0 ≤ (M:ℝ) * (1 - 2 * d / q) := by
    refine mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr ((div_le_one hq').mpr ?_))
    linarith only [h3, Nat.cast_nonneg (α := ℝ) d]
  calc
    _ ≤ μ^2 * ((M:ℝ) * (1 - 2 * d / q))^2 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
      have : ((M:ℝ) * (1 - 2 * d / q))^2 = M^2 * (1 - 4 * d / q) + (M * (2 * d / q))^2 := by ring
      rw [this]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ μ^2 * (∑ x, w x)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h2 2) (sq_nonneg μ)
    _ = ∑ x : ZMod M × ZMod M, μ^2 * (w x.1 * w x.2) := by
      rw [sq (∑ x, w x), Finset.sum_mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := Finset.sum_le_sum fun x _ => h1 x

/-- Paired planes turned by one angle do not exceed a single plane. Three
components are enough. -/
theorem pairing_level_le (p : Pairing N) (hN : 3 ≤ N.val) (hβ : 0 ≤ β) {i j : Fin N}
    (hij : i ≠ j) (η : ℝ) :
    level β (fun _ : ZMod M × ZMod M => p.turn) (fun _ => η) (sectionPotential N β M) ≤
      sectionLevel β hij M η := by
  let a := p.source
  let r := ‖p.turn.op a‖
  have hr : r^2 ≤ ‖a‖^2 := pow_le_pow_left₀ (norm_nonneg _) (p.turn.norm_op_le a) 2
  obtain ⟨k, hk⟩ : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
    by_contra h
    push Not at h
    have hc : Finset.univ ⊆ ({i, j} : Finset (Fin N)) := fun k _ => by
      by_cases hi : k = i
      · exact Finset.mem_insert.mpr (Or.inl hi)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h k hi)))
    have h1 := (Finset.card_le_card hc).trans (Finset.card_le_two)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  let b : SpinSpace N := WithLp.toLp 2 fun c =>
    if c = i then r else if c = k then Real.sqrt (‖a‖^2 - r^2) else 0
  have hb : ‖b‖^2 = ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq, Pairing.inner_eq_sum, Finset.sum_eq_add i k hk.1.symm]
    · change (if i = i then r else _) * (if i = i then r else _) +
        (if k = i then r else if k = k then _ else _) * (if k = i then r else if k = k then _ else _) = _
      rw [ite_eq_left rfl, ite_eq_right hk.1, ite_eq_left rfl, Real.mul_self_sqrt (sub_nonneg.mpr hr)]
      ring
    · intro c _ hc
      change (if c = i then r else if c = k then _ else 0) * _ = 0
      rw [ite_eq_right hc.1, ite_eq_right hc.2, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  have hJ : ‖(plane hij).turn.op b‖^2 = r^2 := by
    rw [← real_inner_self_eq_norm_sq, plane_op, Pairing.inner_eq_sum, Finset.sum_eq_single j]
    · change (if j = i then -b j else if j = j then b i else 0) *
        (if j = i then -b j else if j = j then b i else 0) = r^2
      rw [ite_eq_right hij.symm, ite_eq_left rfl]
      change (if i = i then r else _) * (if i = i then r else _) = r^2
      rw [ite_eq_left rfl, sq]
    · intro c _ hc
      change (if c = i then -b j else if c = j then b i else 0) *
        (if c = i then -b j else if c = j then b i else 0) = 0
      by_cases hi : c = i
      · have hbj : b j = 0 := by
          change (if j = i then r else if j = k then _ else 0) = 0
          rw [ite_eq_right hij.symm, ite_eq_right hk.2.symm]
        rw [ite_eq_left hi, hbj, neg_zero, mul_zero]
      · rw [ite_eq_right hi, ite_eq_right hc, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact p.level_le hβ (bondPotential_mem _ hβ _ _) (bondPotential_invariant _ _ _)
    (plane hij).turn ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb.symm)
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hJ.symm) η

/-- The growth of the layer with the reduced table. -/
theorem log_level_pairs (hr : 2 ∣ r) (hr0 : 0 < r) (hN : 2 * r ≤ N.val) (hβ : 0 ≤ β)
    {i j : Fin N} (hij : i ≠ j)
    (hq : 0 < q) (hd : 0 < d) (hM : 2 * q ∣ M) {η b : ℝ} (hη : 0 < η) (hb : 0 < b) (hb1 : b < 1) :
    Real.log (level β (fun _ : ZMod M × ZMod M => (pairs r hN).turn)
        (reducedTable q d ((1 - b) * η)) (sectionPotential N β M)) -
      Real.log (level β (fun _ : ZMod M × ZMod M => (pairs r hN).turn) 0 (sectionPotential N β M)) ≤
      (1 - b) * (η^2 / 2 * M^2 * rate β i j M η) + 15 * β * Real.pi^2 * M^2 / (2 * b * (q * d)) := by
  let T : ZMod M × ZMod M → Turn N := fun _ => (pairs r hN).turn
  let W := sectionPotential N β M
  let c := β * ∑ e : (ZMod M × ZMod M) × Fin 2,
    5 * ((profile q d (sectionTarget M e) - profile q d e.1) / (2 * b))^2
  have h := level_reduced_bound hβ (quaternionPair hr hN) (fun e : (ZMod M × ZMod M) × Fin 2 => e.1)
    (sectionTarget M) (profile q d) η hb hb1.le
  change level β T (reducedTable q d ((1 - b) * η)) W ≤
    (level β T (fun _ => η) W)^(1 - b) * (Real.exp c * level β T 0 W)^b at h
  have h0 : 0 < level β T 0 W := level_pos hβ _ _ _
  have h1 : 0 < level β T (fun _ => η) W := level_pos hβ _ _ _
  have h2 : 0 < level β T (reducedTable q d ((1 - b) * η)) W := level_pos hβ _ _ _
  have hz : level β T 0 W = sectionLevel β hij M 0 := level_zero_congr β _ _ _
  have hl := Real.log_le_log h2 h
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne'
    (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) h0) _).ne', Real.log_rpow h1,
    Real.log_rpow (mul_pos (Real.exp_pos _) h0), Real.log_mul (Real.exp_pos _).ne' h0.ne',
    Real.log_exp] at hl
  have h3 := Real.log_le_log h1 (pairing_level_le (M := M) (pairs r hN) (by omega) hβ hij η)
  rw [log_sectionLevel hβ hij M hη.ne', ← hz] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hb1.le)
  have h5 : b * c ≤ 15 * β * Real.pi^2 * M^2 / (2 * b * (q * d)) := by
    have hs := sum_profile_le (M := M) (d := d) hq hd hM
    have he : b * c = 5 * β / (4 * b) * ∑ e : (ZMod M × ZMod M) × Fin 2,
        (profile q d (sectionTarget M e) - profile q d e.1)^2 := by
      unfold c
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      field_simp
      ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    field_simp
    ring
  change Real.log (level β T (reducedTable q d ((1 - b) * η)) W) - Real.log (level β T 0 W) ≤ _
  linarith only [hl, h4, h5]

/-- All planes turned by one angle do not exceed a single plane. -/
theorem planes_level_le (hN : 852 ≤ N.val) (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (η : ℝ) :
    level β (fun _ : ZMod M × ZMod M => (planes hN).turn) (fun _ => η) (sectionPotential N β M) ≤
      sectionLevel β hij M η :=
  pairing_level_le (planes hN) (by omega) hβ hij η

/-- The growth of the layer with the reduced table. -/
theorem log_level_reduced (hN : 852 ≤ N.val) (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j)
    (hq : 0 < q) (hd : 0 < d) (hM : 2 * q ∣ M) {η b : ℝ} (hη : 0 < η) (hb : 0 < b) (hb1 : b < 1) :
    Real.log (level β (fun _ : ZMod M × ZMod M => (planes hN).turn)
        (reducedTable q d ((1 - b) * η)) (sectionPotential N β M)) -
      Real.log (level β (fun _ : ZMod M × ZMod M => (planes hN).turn) 0 (sectionPotential N β M)) ≤
      (1 - b) * (η^2 / 2 * M^2 * rate β i j M η) + 15 * β * Real.pi^2 * M^2 / (2 * b * (q * d)) :=
  log_level_pairs (r := 426) ⟨213, rfl⟩ (by norm_num) hN hβ hij hq hd hM hη hb hb1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
