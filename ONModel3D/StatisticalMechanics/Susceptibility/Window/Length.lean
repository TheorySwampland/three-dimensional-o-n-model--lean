module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Hat

/-! The exact hat mass and a uniform count of time translates meeting a
fixed vertex. The latter does not require any lower bound on the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

variable {p n r : ℕ} [NeZero p]

theorem card_shift_le (x : ZMod p) (r : ℕ) :
    (Finset.univ.filter fun d => level (x+d) ≤ r).card ≤ 2 * r + 1 := by
  have h : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  rw [← h]
  refine Finset.card_le_card_of_injOn (fun d => (x+d).valMinAbs) ?_ ?_
  · intro d hd
    have hm : (x+d).valMinAbs.natAbs ≤ r := (Finset.mem_filter.mp hd).2
    exact Finset.mem_Icc.mpr (by dsimp only; omega)
  · intro d _ e _ he
    exact add_left_cancel (ZMod.injective_valMinAbs he)

theorem card_level (hr : 2 * r < p) :
    (Finset.univ.filter fun t : ZMod p => level t ≤ r).card = 2 * r + 1 := by
  refine le_antisymm (by simpa only [zero_add] using card_shift_le (0 : ZMod p) r) ?_
  have h : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  have he (m : ℤ) (hm : m ∈ Finset.Icc (-(r : ℤ)) r) :
      (m : ZMod p).valMinAbs = m := by
    rw [ZMod.valMinAbs_spec]
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
    exact ⟨rfl, by constructor <;> omega⟩
  rw [← h]
  refine Finset.card_le_card_of_injOn (fun m : ℤ => (m : ZMod p)) ?_ ?_
  · intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (m : ZMod p).valMinAbs.natAbs ≤ r
    rw [he m hm]
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
    omega
  · intro i hi j hj hij
    exact (he i hi).symm.trans ((congrArg ZMod.valMinAbs hij).trans (he j hj))

omit [NeZero p] in
theorem a_mul (hn : 0 < n) (t : ZMod p) :
    a n t * n = ∑ r ∈ Finset.range n, if level t ≤ r then (1 : ℝ) else 0 := by
  have h : (Finset.range n).filter (fun r => level t ≤ r) = Finset.Ico (level t) n := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [← Finset.sum_filter, h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  by_cases ht : n ≤ level t
  · rw [a_eq_zero hn ht, zero_mul, Nat.sub_eq_zero_of_le ht, Nat.cast_zero]
  have hp : (0 : ℝ) < n := by positivity
  have hle : (level t : ℝ) / n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast le_of_not_ge ht)
  rw [a, max_eq_left (sub_nonneg.mpr hle), sub_mul, one_mul, div_mul_cancel₀ _ hp.ne',
    Nat.cast_sub (le_of_not_ge ht)]

/-- On a cycle at least as long as the base of the triangle, its mass is
exactly n. Sum the indicators of the concentric integer intervals. -/
theorem mass_eq (hn : 0 < n) (hp : 2 * n ≤ p) : mass p n = n := by
  apply mul_right_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  rw [mass, Finset.sum_mul]
  simp_rw [a_mul hn]
  rw [Finset.sum_comm]
  calc
    _ = ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have h := Finset.mem_range.mp hr
      rw [← Finset.sum_filter, Finset.sum_const, card_level (by omega), nsmul_eq_mul, mul_one]
      push_cast
      rfl
    _ = (n : ℝ) * n := by
      clear hn hp
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
