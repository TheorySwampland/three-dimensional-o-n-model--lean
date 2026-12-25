module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Tangent
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Greedy

/-! The parameters for one dyadic rank, slow/far.md. All quantities are powers of `m`,
the larger one of the rank `m ^ κ` and of the base `m ^ μ`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]


/-- The parameters of one dyadic rank. -/
structure Scale (ζ C₀ m κ μ : ℝ) (D L : ℕ) (W : ℝ) : Prop where
  pos : 0 < ζ
  small : ζ ≤ 1/1000
  one_le : 1 ≤ C₀
  base : 1 ≤ m
  rank_nonneg : 0 ≤ κ
  rank_le : κ ≤ 1
  base_nonneg : 0 ≤ μ
  top : κ = 1 ∨ μ = 1
  depth : m^(10:ℝ) ≤ 2^D
  depth_le : (2:ℝ)^D ≤ 2 * m^(10:ℝ)
  width : 16 * m^(12:ℝ) ≤ 2^L
  depth_width : (D:ℝ) + 2 ≤ W
  width_le : (L:ℝ) + 1 ≤ W

/-- The threshold of the columns. -/
def columnLevel (ζ d m κ : ℝ) : ℝ := d * m^(-κ/2 - ζ/1000)

open scoped Classical in
/-- The threshold of the rows. -/
def rowLevel (c₀ m κ : ℝ) : ℝ := if κ = 1 then c₀ * m^(-(26/100):ℝ) else 2 * c₀

/-- The cost allowed in one segment of the deduction. -/
def segmentCost (d m : ℝ) : ℝ := √d * m^(-(15/100):ℝ)

open scoped Classical in
/-- The label of a time, the given segment of the local variation and for a small rank the segment
of the deduction. -/
def mark {q : ℕ} (f : ℕ → Fin q) (K : ℕ) (G : ℕ → Matrix R C ℝ) (d m κ : ℝ) (j : ℕ) :
    Fin q × Fin (K+1) :=
  (f j, if κ < 1/20 then segment K G (segmentCost d m) j else 0)

variable {ζ C₀ m κ μ W d c₀ : ℝ} {D L K : ℕ}

theorem rpow_exp_le (hm : 1 ≤ m) {a b : ℝ} (h : a ≤ b) : m^a ≤ m^b :=
  Real.rpow_le_rpow_of_exponent_le hm h

theorem rpow_nat (hm : 0 < m) (a : ℝ) (n : ℕ) : (m^a)^n = m^(a*n) := by
  rw [Real.rpow_mul hm.le, Real.rpow_natCast]

namespace Scale

variable (h : Scale ζ C₀ m κ μ D L W)

include h

theorem m_pos : 0 < m := zero_lt_one.trans_le h.base

theorem one_le_width : 1 ≤ W := by
  have := h.width_le
  have : (0:ℝ) ≤ L := Nat.cast_nonneg _
  linarith

theorem columnLevel_pos (hd : 0 < d) : 0 < columnLevel ζ d m κ :=
  mul_pos hd (Real.rpow_pos_of_pos h.m_pos _)

theorem rowLevel_pos (hc : 0 < c₀) : 0 < rowLevel c₀ m κ := by
  rw [rowLevel]
  split_ifs
  · exact mul_pos hc (Real.rpow_pos_of_pos h.m_pos _)
  · linarith

omit [Fintype R] [DecidableEq R] in
/-- The number of the columns. -/
theorem columns_le [Fintype R] {N : ℕ → Matrix R C ℝ} (hd : 0 < d) (hN : ∀ j, K ≤ j → N j = 0)
    (hQ : total (gram N K) ≤ d^2) :
    (#(losses (cum N) (columnLevel ζ d m κ) K) : ℝ) ≤ m^(κ + 2*(ζ/1000)) := by
  have h1 := (card_columns (h.columnLevel_pos (κ := κ) hd) hN).trans hQ
  have h2 : columnLevel ζ d m κ ^ 2 * m^(κ + 2*(ζ/1000)) = d^2 := by
    rw [columnLevel, mul_pow, rpow_nat h.m_pos, mul_assoc, ← Real.rpow_add h.m_pos]
    have : (-κ/2 - ζ/1000) * (2:ℕ) + (κ + 2*(ζ/1000)) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero, mul_one]
  rw [← h2] at h1
  exact le_of_mul_le_mul_left h1 (pow_pos (h.columnLevel_pos hd) 2)

/-- The width is sufficient for the columns with all intervals. -/
theorem width_columns {n : ℕ} (hn : (n:ℝ) ≤ m^(κ + 2*(ζ/1000))) :
    2 * (n * 2^(D+1)) < 2^L := by
  have h0 := h.m_pos
  have h1 : (n:ℝ) ≤ m^(2:ℝ) := hn.trans (rpow_exp_le h.base (by linarith [h.rank_le, h.small]))
  have h2 : m^(2:ℝ) * m^(10:ℝ) = m^(12:ℝ) := by rw [← Real.rpow_add h0]; norm_num
  have h3 : (2:ℝ) * (n * 2^(D+1)) < 2^L := by
    calc (2:ℝ) * (n * 2^(D+1)) = 4 * (n * 2^D) := by ring
      _ ≤ 4 * (m^(2:ℝ) * (2 * m^(10:ℝ))) := by
        have := h.depth_le
        gcongr
      _ = 8 * m^(12:ℝ) := by rw [← h2]; ring
      _ < 16 * m^(12:ℝ) := by
        have := Real.rpow_pos_of_pos h0 12
        linarith
      _ ≤ _ := h.width
  exact_mod_cast h3

omit [Fintype C] [DecidableEq C] in
/-- The number of the removed rows. -/
theorem rows_le {A : ℕ → Matrix R R ℝ} {B : Matrix R R ℝ} (hc : 0 < c₀) (hA : ∀ j, (A j)ᵀ = A j)
    (hB : ∀ j ≤ K, ∀ y, y ⬝ᵥ A j *ᵥ y ≤ y ⬝ᵥ B *ᵥ y) (hB' : Schatten.norm (7/2) B ≤ c₀) :
    (κ = 1 → (#(losses A (rowLevel c₀ m κ) K) : ℝ) ≤ m^(91/100:ℝ)) ∧
      (κ ≠ 1 → losses A (rowLevel c₀ m κ) K = ∅) := by
  have h0 := h.m_pos
  have h1 := (card_losses hA (h.rowLevel_pos (κ := κ) hc) hB).trans
    (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) hB' (by norm_num))
  constructor
  · intro hκ
    rw [rowLevel, ite_eq_left hκ] at h1 ⊢
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg h0.le _), ← Real.rpow_mul h0.le] at h1
    have h2 : 0 < c₀^(7/2:ℝ) := Real.rpow_pos_of_pos hc _
    have h3 : m^(-(26/100:ℝ) * (7/2)) * m^(91/100:ℝ) = 1 := by
      rw [← Real.rpow_add h0]; norm_num
    have h4 := Real.rpow_pos_of_pos h0 (-(26/100:ℝ) * (7/2))
    set n : ℝ := (#(losses A (c₀ * m^(-(26/100):ℝ)) K) : ℝ)
    have h5 : n * m^(-(26/100:ℝ) * (7/2)) ≤ 1 := by
      by_contra! h6
      nlinarith
    rw [← h3, mul_comm n] at h5
    exact le_of_mul_le_mul_left h5 h4
  · intro hκ
    rw [rowLevel, ite_eq_right hκ, Real.mul_rpow two_pos.le hc.le] at h1
    have h2 : 0 < c₀^(7/2:ℝ) := Real.rpow_pos_of_pos hc _
    have h3 : (1:ℝ) < 2^(7/2:ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
    rw [rowLevel, ite_eq_right hκ]
    by_contra h4
    have h5 : (1:ℝ) ≤ #(losses A (2*c₀) K) := by
      exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h4)
    have h6 : 1 * (2^(7/2:ℝ) * c₀^(7/2:ℝ)) ≤ c₀^(7/2:ℝ) :=
      (mul_le_mul_of_nonneg_right h5 (by positivity)).trans h1
    nlinarith

omit [Fintype C] [DecidableEq C] in
theorem width_rows {A : ℕ → Matrix R R ℝ}
    (hr : (κ = 1 → (#(losses A (rowLevel c₀ m κ) K) : ℝ) ≤ m^(91/100:ℝ)) ∧
      (κ ≠ 1 → losses A (rowLevel c₀ m κ) K = ∅)) :
    #(losses A (rowLevel c₀ m κ) K) < 2^L := by
  by_cases hκ : κ = 1
  · have h1 := (hr.1 hκ).trans (rpow_exp_le h.base (show (91/100:ℝ) ≤ 12 by norm_num))
    have h2 := Real.rpow_pos_of_pos h.m_pos 12
    have h3 : (#(losses A (rowLevel c₀ m κ) K) : ℝ) < 2^L := by linarith [h.width]
    exact_mod_cast h3
  · rw [hr.2 hκ, card_empty]; positivity

/-- The number of the segments. -/
theorem marks_le {q : ℕ} (hq : (q:ℝ) ≤ C₀ * m^(1/10000:ℝ)) (f : ℕ → Fin q) (hd : 0 < d)
    {G : ℕ → Matrix R C ℝ} (hG : Factors K G (fun j => j < K) √d) :
    (#((range K).image (mark f K G d m κ)) : ℝ) ≤
      if κ < 1/20 then 2 * C₀ * m^(1/10000 + 105/100:ℝ) else C₀ * m^(1/10000:ℝ) := by
  classical
  have h0 := h.m_pos
  have hs : 0 < √d := Real.sqrt_pos.mpr hd
  split_ifs with hκ
  · have h1 : 0 < segmentCost d m := mul_pos hs (Real.rpow_pos_of_pos h0 _)
    have h2 := card_segment h1 hG f
    have h3 : mark f K G d m κ = fun j => (f j, segment K G (segmentCost d m) j) := by
      ext1 j; rw [mark, ite_eq_left hκ]
    rw [h3]
    have h4 : (√d / segmentCost d m)^7 = m^(105/100:ℝ) := by
      have : √d / segmentCost d m = m^(15/100:ℝ) := by
        rw [segmentCost, div_mul_eq_div_div, div_self hs.ne', Real.rpow_neg h0.le, one_div, inv_inv]
      rw [this, rpow_nat h0]; norm_num
    rw [h4, Fintype.card_fin] at h2
    have h5 : 1 ≤ m^(105/100:ℝ) := Real.one_le_rpow h.base (by norm_num)
    refine h2.trans ?_
    rw [Real.rpow_add h0]
    calc (q:ℝ) * (m^(105/100:ℝ) + 1) ≤ (C₀ * m^(1/10000:ℝ)) * (2 * m^(105/100:ℝ)) :=
          mul_le_mul hq (by linarith) (by positivity) ((Nat.cast_nonneg q).trans hq)
      _ = _ := by ring
  · refine le_trans ?_ hq
    have h1 : (range K).image (mark f K G d m κ) ⊆ univ ×ˢ {0} := fun p hp => by
      obtain ⟨j,-,rfl⟩ := mem_image.mp hp
      rw [mark, ite_eq_right hκ]; simp
    have h2 := card_le_card h1
    rw [card_product, card_univ, Fintype.card_fin, card_singleton, mul_one] at h2
    exact_mod_cast h2

end Scale

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
