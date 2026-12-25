module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Flow
import Mathlib.Algebra.Order.Star.Real

/-! The gain of a double insertion on pairs of windows: for a low table with a small
square norm on windows, for current tables which are small on windows, and for a static table whose
fourth norm on windows beats the number of the windows. See positive/insert.md, the section on
products of two low matrices, and positive/creation.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b n : ℕ} {Λ : Scale V}
  [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]
  {F : O → Matrix (C ⊕ Old V n) (C ⊕ Old V n) ℝ} {CX : Matrix (Old V n) (Old V n) ℝ}
  {CY : Matrix C C ℝ} {K : Matrix O (Fin b → V) ℝ} {r₀ m i : ℕ} {α cX cY e : ℝ}

/-- The bound of the current tables on a window of the old slots. -/
def oldBound (Λ : Scale V) (CX : Matrix (Old V n) (Old V n) ℝ) (cY : ℝ) (r₀ i : ℕ) (s : Fin 2)
    (t : Fin (Λ.T / width Λ (r₀*2^i) + 4)) : ℝ :=
  √(norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t
    (columnPart (oldLabel Λ (width Λ (r₀*2^i)) s) t CX)) * cY)

omit [Fintype O] [DecidableEq O] in
theorem row_oldBound (hF : Corner F CX CY) (hY : norm 4 CY ≤ cY) (r₀ i : ℕ) (s : Fin 2) (o : O)
    (t : Fin (Λ.T / width Λ (r₀*2^i) + 4)) :
    norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (F o).toBlocks₂₁) ≤
      oldBound Λ CX cY r₀ i s t :=
  (hF.norm_row_le _ o t).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hY (norm_nonneg 4 _)))

theorem sum_oldBound (hY : 0 ≤ cY) (CX : Matrix (Old V n) (Old V n) ℝ) (hX : norm 4 CX ≤ cX)
    (r₀ i : ℕ) (s : Fin 2) : ∑ t, oldBound Λ CX cY r₀ i s t ^ 8 ≤ √(cX*cY) ^ 8 := by
  refine (sum_corner_pow_le CX (oldLabel Λ (width Λ (r₀*2^i)) s) hY
    (b := oldBound Λ CX cY r₀ i s) fun t => (Real.sq_sqrt (mul_nonneg (norm_nonneg 4 _) hY)).le).trans ?_
  have h1 := norm_nonneg 4 CX
  have h2 : √(cX*cY)^8 = (cX*cY)^4 := by
    rw [show 8 = 2*4 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg (h1.trans hX) hY)]
  rw [h2]
  gcongr

theorem pair_bound {D e : ℝ} (hX : 0 ≤ cX) (hY : 0 ≤ cY) (hα : 0 ≤ α)
    (h : D ≤ α^2 * decay r₀ i (2*e) * (cX*cY)) : √D ≤ α * √(cX*cY) * decay r₀ i e := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (decay_nonneg _ _ _), ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hX hY), decay_sq]
  linarith

omit [DecidableEq O] in
/-- A low table with a small square norm on the windows. -/
theorem pair_mix (hK : NewGain Λ r₀ m 2 K α (4*e)) (hX : norm 4 CX ≤ cX) (hY : 0 ≤ cY) (hi : i < m)
    (s : Fin 2) (a : Fin b) (δ : Fin 3) :
    pairSum Λ (width Λ (r₀*2^i)) K a δ (oldBound Λ CX cY r₀ i s) ≤
      α * √(cX*cY) * decay r₀ i e := by
  have hα := (norm_nonneg 2 K).trans hK.1
  have hX0 := (norm_nonneg 4 CX).trans hX
  have hd := decay_nonneg r₀ i (4*e)
  refine pair_bound hX0 hY hα ?_
  have h1 : ∑ t, norm 4 (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K) ^ 2 ≤ norm 2 K ^ 2 :=
    (sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg 4 _) (norm_four_le_two _) 2).trans
      (sum_columnPart_two _ K).le
  have h2 := sum_sq_mul_sq_root _ (oldBound Λ CX cY r₀ i s) (mul_nonneg hα hd)
    (fun t => norm_nonneg 4 (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K))
    (fun t => (norm_four_le_two _).trans (hK.2 i hi a δ t)) (norm_nonneg 2 K) h1
    (sum_oldBound hY CX hX r₀ i s)
  rw [Real.sq_sqrt (mul_nonneg hX0 hY)] at h2
  refine h2.trans ?_
  have h3 : α^(3/2:ℝ) * (α * decay r₀ i (4*e))^(1/2:ℝ) = α^2 * decay r₀ i (2*e) := by
    rw [Real.mul_rpow hα hd, ← Real.sqrt_eq_rpow (decay _ _ _), show 4*e = 2*(2*e) by ring,
      sqrt_decay, ← mul_assoc, ← Real.rpow_add' hα (by norm_num)]
    norm_num
  have h4 := norm_nonneg 2 K
  have h5 := hK.1
  calc _ ≤ α^(3/2:ℝ) * (α * decay r₀ i (4*e))^(1/2:ℝ) * (cX*cY) := by gcongr
    _ = _ := by rw [h3]

omit [DecidableEq O] in
/-- Current tables which are small on the windows. -/
theorem pair_max (hK : norm 2 K ≤ α) (hX : OldGain Λ r₀ m CX cX (2*e)) (hY : 0 ≤ cY) (hi : i < m)
    (s : Fin 2) (a : Fin b) (δ : Fin 3) :
    pairSum Λ (width Λ (r₀*2^i)) K a δ (oldBound Λ CX cY r₀ i s) ≤
      α * √(cX*cY) * decay r₀ i e := by
  have hα := (norm_nonneg 2 K).trans hK
  have hX0 := (norm_nonneg 4 CX).trans hX.1
  have hd := decay_nonneg r₀ i (2*e)
  refine pair_bound hX0 hY hα ?_
  have h1 : ∑ t, norm 4 (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K) ^ 2 ≤ α ^ 2 :=
    ((sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg 4 _) (norm_four_le_two _) 2).trans
      (sum_columnPart_two _ K).le).trans (pow_le_pow_left₀ (norm_nonneg 2 K) hK 2)
  calc _ ≤ ∑ t, norm 4 (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K) ^ 2 *
        (cX * decay r₀ i (2*e) * cY) := sum_le_sum fun t _ => by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [oldBound, Real.sq_sqrt (mul_nonneg (norm_nonneg 4 _) hY)]
          exact mul_le_mul_of_nonneg_right (hX.2 i hi s t) hY
    _ ≤ α^2 * (cX * decay r₀ i (2*e) * cY) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

omit [Fintype V] [DecidableEq V] in
/-- The number of the windows. -/
theorem card_window (hT : 0 < Λ.T) (hA : 0 ≤ Λ.A) (h₀ : 0 < r₀) (i : ℕ) :
    ((Λ.T / width Λ (r₀*2^i) + 4 : ℕ) : ℝ) ≤ 5 * decay r₀ i (-(Λ.A/2)) := by
  have hr : (1:ℝ) ≤ ((r₀*2^i : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos h₀ (by positivity : 0 < 2^i)
  have hr0 : (0:ℝ) < ((r₀*2^i : ℕ) : ℝ) := by linarith
  have hT' : (0:ℝ) < Λ.T := Nat.cast_pos.mpr hT
  have h1 : (1:ℝ) ≤ decay r₀ i (-(Λ.A/2)) := by
    rw [decay, neg_neg]; exact Real.one_le_rpow hr (by linarith)
  have h2 : ((Λ.T / width Λ (r₀*2^i) : ℕ) : ℝ) ≤ decay r₀ i (-(Λ.A/2)) := by
    refine Nat.cast_div_le.trans ?_
    have h3 : (Λ.T:ℝ) * ((r₀*2^i : ℕ) : ℝ)^(-(Λ.A/2)) ≤ width Λ (r₀*2^i) := Nat.le_ceil _
    have h4 : (0:ℝ) < width Λ (r₀*2^i) :=
      Nat.cast_pos.mpr (width_pos Λ hT (Nat.mul_pos h₀ (by positivity)))
    rw [div_le_iff₀ h4]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by linarith))
    rw [decay, neg_neg, mul_left_comm, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one]
  push_cast
  linarith

omit [DecidableEq O] in
/-- A static table: the fourth norm on the windows beats the number of the windows. -/
theorem pair_count (hT : 0 < Λ.T) (h₀ : 0 < r₀) (hK : NewGain Λ r₀ m 4 K α (e + 3*Λ.A/16))
    (hX : norm 4 CX ≤ cX) (hY : 0 ≤ cY) (hi : i < m) (s : Fin 2) (a : Fin b) (δ : Fin 3) :
    pairSum Λ (width Λ (r₀*2^i)) K a δ (oldBound Λ CX cY r₀ i s) ≤
      α * √(4*cX*cY) * decay r₀ i e := by
  have hα := (norm_nonneg 4 K).trans hK.1
  have hX0 := (norm_nonneg 4 CX).trans hX
  have hA := Λ.A_nonneg
  have hr : (1:ℝ) ≤ ((r₀*2^i : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos h₀ (by positivity : 0 < 2^i)
  have hr0 : (0:ℝ) < ((r₀*2^i : ℕ) : ℝ) := by linarith
  refine pair_bound (by positivity) hY hα ?_
  set N : ℝ := ((Λ.T / width Λ (r₀*2^i) + 4 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 := sum_sq_mul_sq_root (fun _ : Fin (Λ.T / width Λ (r₀*2^i) + 4) => (1:ℝ))
    (oldBound Λ CX cY r₀ i s) zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl)
    (Real.sqrt_nonneg N) (by rw [Real.sq_sqrt hN0]; simp [hN]) (sum_oldBound hY CX hX r₀ i s)
  rw [Real.sq_sqrt (mul_nonneg hX0 hY), Real.one_rpow, mul_one, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hN0, show (1/2 : ℝ) * (3/2) = 3/4 by norm_num] at h1
  have h2 : N^(3/4:ℝ) ≤ 4 * decay r₀ i (-(3*Λ.A/8)) := by
    have h3 := Real.rpow_le_rpow hN0 (card_window hT hA h₀ i) (by norm_num : (0:ℝ) ≤ 3/4)
    refine h3.trans ?_
    rw [Real.mul_rpow (by norm_num) (decay_nonneg _ _ _)]
    have h4 : (5:ℝ)^(3/4:ℝ) ≤ 4 := by
      have h5 : ((5:ℝ)^(3/4:ℝ))^4 ≤ 4^4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
    have h5 : decay r₀ i (-(Λ.A/2)) ^ (3/4:ℝ) = decay r₀ i (-(3*Λ.A/8)) := by
      rw [decay, decay, ← Real.rpow_mul hr0.le]; congr 1; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4 (decay_nonneg _ _ _)
  have h6 : decay r₀ i (e + 3*Λ.A/16) ^ 2 * decay r₀ i (-(3*Λ.A/8)) = decay r₀ i (2*e) := by
    rw [decay_sq, decay, decay, decay, ← Real.rpow_add hr0]; congr 1; ring
  have hd := decay_nonneg r₀ i (e + 3*Λ.A/16)
  calc _ ≤ ∑ t, (α * decay r₀ i (e + 3*Λ.A/16))^2 * (1^2 * oldBound Λ CX cY r₀ i s t ^ 2) :=
        sum_le_sum fun t _ => by
          rw [one_pow, one_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg 4 _)
            (hK.2 i hi a δ t) 2) (sq_nonneg _)
    _ ≤ (α * decay r₀ i (e + 3*Λ.A/16))^2 * (4 * decay r₀ i (-(3*Λ.A/8)) * (cX*cY)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2
          (mul_nonneg hX0 hY))) (sq_nonneg _)
    _ = α^2 * (decay r₀ i (e + 3*Λ.A/16) ^ 2 * decay r₀ i (-(3*Λ.A/8))) * (4*cX*cY) := by ring
    _ = _ := by rw [h6]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
