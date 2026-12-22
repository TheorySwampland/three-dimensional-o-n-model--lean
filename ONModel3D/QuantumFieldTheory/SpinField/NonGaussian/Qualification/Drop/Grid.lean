module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A transverse square of side m^6, with lattice spacing 16r.
Three ranges of offsets suffice. Per row each range costs at most
a constant times m^4 g(r), from a total of m^12 entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r q m N : ℕ}

def planeSite (r : ℕ) (a : Fin N × Fin N) : Site :=
  ![0, ↑(16*r : ℕ) * (a.1.val : ℤ), ↑(16*r : ℕ) * (a.2.val : ℤ)]

def neighbors (a : Fin N × Fin N) (q : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun b =>
    ((a.1.val : ℤ) - b.1.val).natAbs < q ∧ ((a.2.val : ℤ) - b.2.val).natAbs < q

theorem neighbors_card (a : Fin N × Fin N) (hq : 0 < q) :
    ((neighbors a q).card : ℝ) ≤ 9 * (q : ℝ)^2 := by
  let I := Finset.Icc (-(q : ℤ)) (q : ℤ)
  have hi : I.card ≤ 3*q := by rw [Int.card_Icc]; omega
  have h : (neighbors a q).card ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn
      (fun b => ((a.1.val : ℤ) - b.1.val, (a.2.val : ℤ) - b.2.val)) ?_ ?_
    · intro b hb
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hb).2
      simp only [Finset.mem_coe, Finset.mem_product, I, Finset.mem_Icc]
      omega
    · intro b _ c _ h
      simp only [Prod.mk.injEq, sub_right_inj, Nat.cast_inj] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [Finset.card_product] at h
  have hu : (neighbors a q).card ≤ 9*q^2 :=
    h.trans ((Nat.mul_le_mul hi hi).trans_eq (by ring))
  exact_mod_cast hu

theorem planeSite_zero (r : ℕ) (a : Fin N × Fin N) : planeSite r a 0 = 0 := rfl

theorem planeSite_sub_one (r : ℕ) (a b : Fin N × Fin N) :
    ((planeSite r a - planeSite r b) 1).natAbs =
      16*r*((a.1.val : ℤ) - b.1.val).natAbs := by
  change ((↑(16*r : ℕ) : ℤ) * a.1.val - ↑(16*r : ℕ) * b.1.val).natAbs = _
  rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]

theorem planeSite_sub_two (r : ℕ) (a b : Fin N × Fin N) :
    ((planeSite r a - planeSite r b) 2).natAbs =
      16*r*((a.2.val : ℤ) - b.2.val).natAbs := by
  change ((↑(16*r : ℕ) : ℤ) * a.2.val - ↑(16*r : ℕ) * b.2.val).natAbs = _
  rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]

theorem short_outside (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hq : 0 < q)
    {a b : Fin N × Fin N} (h : b ∉ neighbors a q) :
    planeDiff ν r r (planeSite r a - planeSite r b) ≤ 5 / (q : ℝ)^2 * axial ν r := by
  have hx : (planeSite r a - planeSite r b) 0 = 0 := sub_self (0 : ℤ)
  by_cases h₁ : q ≤ ((a.1.val : ℤ) - b.1.val).natAbs
  · exact short_difference_far hν hr hq hx (i := 1) (by decide)
      (by rw [planeSite_sub_one]; exact Nat.mul_le_mul_left _ h₁)
  have h₂ : q ≤ ((a.2.val : ℤ) - b.2.val).natAbs :=
    le_of_not_gt fun h₂ => h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_not_ge h₁, h₂⟩)
  exact short_difference_far hν hr hq hx (i := 2) (by decide)
    (by rw [planeSite_sub_two]; exact Nat.mul_le_mul_left _ h₂)

theorem short_entry (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m)
    (a b : Fin N × Fin N) :
    planeDiff ν r r (planeSite r a - planeSite r b) ≤
      (if b ∈ neighbors a (m^2) then axial ν r else 0) +
      (if b ∈ neighbors a (m^4) then 5 / (m : ℝ)^4 * axial ν r else 0) +
      5 / (m : ℝ)^8 * axial ν r := by
  have hg := axial_nonneg hν r
  by_cases h₂ : b ∈ neighbors a (m^2)
  · rw [ite_eq_left h₂]
    exact (short_difference_le hν (by rw [Pi.sub_apply, planeSite_zero, planeSite_zero,
      sub_self]) r).trans ((le_add_of_nonneg_right (by split <;> positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right h₂, zero_add]
  by_cases h₄ : b ∈ neighbors a (m^4)
  · rw [ite_eq_left h₄]
    have h := short_outside hν hr (by positivity) h₂
    rw [Nat.cast_pow, ← pow_mul] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right h₄, zero_add]
    have h := short_outside hν hr (by positivity) h₄
    rw [Nat.cast_pow, ← pow_mul] at h
    exact h

theorem short_row (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m)
    (a : Fin (m^6) × Fin (m^6)) :
    (∑ b : Fin (m^6) × Fin (m^6), planeDiff ν r r (planeSite r a - planeSite r b)) ≤
      59 * (m : ℝ)^4 * axial ν r := by
  have hg := axial_nonneg hν r
  refine (Finset.sum_le_sum (s := Finset.univ) fun b _ => short_entry hν hr hm a b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
  simp only [Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (neighbors_card a (by positivity : 0 < m^2)) hg)
    (mul_le_mul_of_nonneg_right (neighbors_card a (by positivity : 0 < m^4))
      (by positivity : 0 ≤ 5 / (m : ℝ)^4 * axial ν r))) _).trans_eq ?_
  push_cast
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
