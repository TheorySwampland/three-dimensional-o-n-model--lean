module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Almost surely the displacement of the representatives in a doubling box is
eventually below the cube root of the scale, by the tail of the displacement and
the Borel--Cantelli lemma, road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site}
  {C c : ℝ} {p : ℝ≥0∞}

private theorem third_ge (j : ℕ) : 2 ^ j ≤ 4 * (2 ^ (j/3)) ^ 3 := by
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

private theorem third_inv (j : ℕ) : ((2 ^ (j/3) : ℕ) : ℝ)⁻¹ ≤ 2 * (4/5) ^ j := by
  have h1 : (4/5 : ℝ) ^ (3 * (j/3) + 2) ≤ (4/5) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1/2 : ℝ) ^ (j/3) ≤ ((4/5) ^ 3) ^ (j/3) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_add, pow_mul] at h1
  have h3 : ((2 ^ (j/3) : ℕ) : ℝ)⁻¹ = (1/2) ^ (j/3) := by
    push_cast
    rw [one_div, inv_pow]
  rw [h3]
  have h4 : (0:ℝ) < ((4/5) ^ 3) ^ (j/3) := by positivity
  linarith only [h1, h2, h4]

theorem ae_near (hC : 0 ≤ C) (hc : 0 < c) (hs : IsSparse Q D p C c) :
    ∀ᵐ ω ∂Q, ∀ (z : Site) (s : ℕ), 0 < s → ∀ᶠ j : ℕ in atTop, ∀ x ∈ move z (box (2 ^ j * s)),
      dist x (agent (D ω) x) < ((2 ^ (j/3) : ℕ) : ℝ) := by
  obtain ⟨K, hK, h⟩ := exists_near hC hc
  obtain ⟨K', hK', hp⟩ := exists_stretch_pow (half_pos hc) 10
  refine ae_all_iff.mpr fun z => ae_all_iff.mpr fun s => ?_
  rcases s.eq_zero_or_pos with rfl | hs0
  · exact ae_of_all _ fun ω h => absurd h (lt_irrefl 0)
  let A (j : ℕ) : Set Ω := ⋃ x ∈ move z (box (2 ^ j * s)), {ω | ∃ y,
    (y = x ∨ agent (D ω) y = x) ∧ ((2 ^ (j/3) : ℕ) : ℝ) ≤ dist y (agent (D ω) y)}
  let B := 1728 * (s:ℝ) ^ 3 * K * K' * 2
  have hB : 0 ≤ B := by
    have h1 : 0 ≤ K := by linarith only [hK]
    have h2 : 0 ≤ K' := by linarith only [hK']
    positivity
  have hA (j : ℕ) : Q (A j) ≤ p * ENNReal.ofReal (B * (4/5) ^ j) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ =>
      h hs x (2 ^ (j/3))).trans ?_)
    rw [nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), move, Finset.card_map, Pressure.box_card]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    set m : ℝ := ((2 ^ (j/3) : ℕ) : ℝ) with hm
    have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast Nat.one_le_two_pow
    have hm0 : 0 < m := one_pos.trans_le hm1
    have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
    have h2j : (2:ℝ) ^ j ≤ 4 * m ^ 3 := by rw [hm]; exact_mod_cast third_ge j
    have h1j : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have h1 : (((2 * (2 ^ j * s) + 1) ^ 3 : ℕ) : ℝ) ≤ 1728 * (s:ℝ) ^ 3 * m ^ 9 := by
      push_cast
      have h2 : 2 * (2 ^ j * (s:ℝ)) + 1 ≤ 12 * s * m ^ 3 := by
        have h3 : (1:ℝ) ≤ 2 ^ j * s := one_le_mul_of_one_le_of_one_le h1j hs1
        have h4 := mul_le_mul_of_nonneg_right h2j (by positivity : (0:ℝ) ≤ s)
        linarith only [h3, h4]
      calc _ ≤ (12 * s * m ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
        _ = _ := by ring
    have h5 : m ^ 9 * stretch (c/2) m ≤ K' * (2 * (4/5) ^ j) := by
      have h6 := (hp m hm0.le).trans (mul_le_of_le_one_right (by linarith only [hK'])
        (stretch_le_one (by positivity) hm0.le))
      have h7 : m ^ 9 * stretch (c/2) m = (m ^ 10 * stretch (c/2) m) * m⁻¹ := by field_simp
      rw [h7]
      exact mul_le_mul h6 (third_inv j) (by positivity) (by linarith only [hK'])
    calc
      _ ≤ 1728 * (s:ℝ) ^ 3 * m ^ 9 * (K * stretch (c/2) m) := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (by linarith only [hK]) (stretch_pos _ _).le)
      _ = 1728 * (s:ℝ) ^ 3 * K * (m ^ 9 * stretch (c/2) m) := by ring
      _ ≤ 1728 * (s:ℝ) ^ 3 * K * (K' * (2 * (4/5) ^ j)) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (by positivity) (by linarith only [hK]))
      _ = _ := by simp only [B]; ring
  have hsum : ∑' j, Q (A j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hA)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)]
    exact ENNReal.mul_ne_top hs.finite ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω _
  filter_upwards [hω] with j hj x hx
  by_contra hn
  exact hj (Set.mem_biUnion hx ⟨x, .inl rfl, not_lt.mp hn⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
