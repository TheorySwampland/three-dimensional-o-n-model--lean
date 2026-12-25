module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Label
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The gains `NewGain` and `SumGain` of a low table on the windows of all ranks from its
bounds on the dyadic cells. See positive/insert.md (3), (7) and positive/pinch.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O : Type} [Fintype V] [DecidableEq V] {b n r₀ m : ℕ} [Fintype O] {Λ : Scale V}

omit [Fintype V] [DecidableEq V] in
theorem width_le (Λ : Scale V) {r : ℕ} (hr : 0 < r) : width Λ r ≤ Λ.T + 1 := by
  refine (Nat.ceil_le.mpr ?_).trans (Nat.le_succ _)
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr)
    (by have := Λ.A_nonneg; linarith)

omit [Fintype V] [DecidableEq V] in
/-- A power of the width of the cells at the level of a rank is a power of the rank. -/
theorem cell_decay {i : ℕ} {θ e : ℝ} (hr : 0 < r₀*2^i) (hT : ((r₀*2^i : ℕ):ℝ)^(Λ.A/2) ≤ Λ.T+1)
    (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ) :
    (((1:ℝ)/2)^level Λ.T (width Λ (r₀*2^i)))^θ ≤ 4^θ * decay r₀ i e := by
  have hr1 : (1:ℝ) ≤ ((r₀*2^i : ℕ):ℝ) := by exact_mod_cast hr
  refine (Real.rpow_le_rpow (by positivity) (level_decay hr hT) hθ).trans ?_
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [decay, ← Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)

/-- A power of the width on the cells of one slot gives the gain on the windows. -/
theorem newGain_of_cell {p α θ e : ℝ} (hp : 1 < p) {K : Matrix O (Fin b → V) ℝ}
    (hr : Ranks Λ b n r₀ m) (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ)
    (hT : ∀ i < m, ((r₀*2^i : ℕ):ℝ)^(Λ.A/2) ≤ Λ.T+1) (h0 : norm p K ≤ α)
    (h : ∀ k, 2^k ≤ Λ.T+1 → ∀ a c, norm p (columnPart (cell Λ k a) c K) ≤ α * (((1:ℝ)/2)^k)^θ) :
    NewGain Λ r₀ m p K (2 * 4^θ * α) e := by
  have hα := (norm_nonneg p K).trans h0
  have h4 : (1:ℝ) ≤ 4^θ := Real.one_le_rpow (by norm_num) hθ
  refine ⟨h0.trans (le_mul_of_one_le_left hα (by linarith)), fun i hi a δ t => ?_⟩
  have hr0 : 0 < r₀*2^i := Nat.mul_pos ((Nat.lt_of_lt_of_le Λ.one_le
    ((Nat.le_add_right _ _).trans hr.first))) (by positivity)
  have hw := width_pos Λ hr.height_pos hr0
  have hk := level_le (width_le Λ hr0) hw
  rw [columnPart_window hk hw a δ t K]
  have h2 (c : ℕ) := (norm_part_le hp (newLabel Λ (width Λ (r₀*2^i)) a δ) t
    (columnPart (cell Λ (level Λ.T (width Λ (r₀*2^i))) a) c K)).trans
      (h _ ((Nat.le_mul_of_pos_left _ hw).trans hk) a c)
  have h3 := mul_le_mul_of_nonneg_left (cell_decay hr0 (hT i hi) hθ he) hα
  refine (Schatten.norm_add_le hp _ _).trans ((add_le_add (h2 _) (h2 _)).trans ?_)
  linarith

/-- The fourth powers over the cells give the fourth powers over the windows. -/
theorem sumGain_of_cell {α θ e : ℝ} {K : Matrix O (Fin b → V) ℝ}
    (hr : Ranks Λ b n r₀ m) (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ)
    (hT : ∀ i < m, ((r₀*2^i : ℕ):ℝ)^(Λ.A/2) ≤ Λ.T+1) (h0 : norm 4 K ≤ α)
    (h : ∀ k, 2^k ≤ Λ.T+1 → ∀ a, ∑ c ∈ range (2^k), norm 4 (columnPart (cell Λ k a) c K) ^ 4 ≤
      (α * (((1:ℝ)/2)^k)^θ) ^ 4) :
    SumGain Λ r₀ m K (2 * 4^θ * α) e := by
  have hα := (norm_nonneg 4 K).trans h0
  have h4 : (1:ℝ) ≤ 4^θ := Real.one_le_rpow (by norm_num) hθ
  refine ⟨h0.trans (le_mul_of_one_le_left hα (by linarith)), fun i hi a δ => ?_⟩
  have hr0 : 0 < r₀*2^i := Nat.mul_pos ((Nat.lt_of_lt_of_le Λ.one_le
    ((Nat.le_add_right _ _).trans hr.first))) (by positivity)
  have hw := width_pos Λ hr.height_pos hr0
  set w := width Λ (r₀*2^i)
  set k := level Λ.T w
  have hk : w * 2^k ≤ Λ.T+1 := level_le (width_le Λ hr0) hw
  let D (c : ℕ) := columnPart (cell Λ k a) c K
  have hD (c : ℕ) (hc : c ∉ range (2^k)) : norm 4 (D c) = 0 := by
    have h1 : D c = 0 := Matrix.ext fun o x => by
      have h2 : cell Λ k a x ≠ c := fun h2 => hc (mem_range.mpr (h2 ▸ dyadic_lt (Λ.height_le _)))
      exact ite_eq_right h2
    rw [h1, Schatten.norm_zero (by norm_num)]
  have h1 (t : Fin (Λ.T/w+4)) : norm 4 (columnPart (newLabel Λ w a δ) t K) ^ 4 ≤
      8 * ∑ c ∈ range (2^k), norm 4 (columnPart (newLabel Λ w a δ) t (D c)) ^ 4 := by
    have h2 := columnPart_window hk hw a δ t K
    let c₀ := dyadic Λ.T k ((t.val-δ.val)*w)
    let f (c : ℕ) := norm 4 (columnPart (newLabel Λ w a δ) t (D c))
    have hf (c : ℕ) : 0 ≤ f c := norm_nonneg 4 _
    have hf0 (c : ℕ) (hc : c ∉ range (2^k)) : f c = 0 :=
      le_antisymm ((norm_part_le (by norm_num) _ t (D c)).trans (hD c hc).le) (hf c)
    have h3 : norm 4 (columnPart (newLabel Λ w a δ) t K) ≤ f c₀ + f (c₀+1) := by
      rw [h2]; exact Schatten.norm_add_le (by norm_num) _ _
    have h5 : f c₀ ^ 4 + f (c₀+1) ^ 4 ≤ ∑ c ∈ range (2^k), f c ^ 4 := by
      have h6 : ∑ c ∈ ({c₀,c₀+1} : Finset ℕ), f c ^ 4 = f c₀ ^ 4 + f (c₀+1) ^ 4 :=
        sum_pair (Nat.succ_ne_self c₀).symm
      rw [← h6, ← sum_filter_add_sum_filter_not ({c₀,c₀+1} : Finset ℕ) (· ∈ range (2^k))]
      have h7 : ∑ c ∈ ({c₀,c₀+1} : Finset ℕ) with c ∉ range (2^k), f c ^ 4 = 0 :=
        sum_eq_zero fun c hc => by rw [hf0 c (mem_filter.mp hc).2]; norm_num
      rw [h7, add_zero]
      exact sum_le_sum_of_subset_of_nonneg (fun c hc => (mem_filter.mp hc).2)
        fun c _ _ => pow_nonneg (hf c) 4
    have h8 : (f c₀ + f (c₀+1))^4 ≤ 8 * (f c₀ ^ 4 + f (c₀+1) ^ 4) := by
      have h9 : (f c₀ + f (c₀+1))^2 ≤ 2 * (f c₀ ^ 2 + f (c₀+1) ^ 2) := by
        nlinarith [sq_nonneg (f c₀ - f (c₀+1))]
      have h10 := pow_le_pow_left₀ (sq_nonneg _) h9 2
      nlinarith [sq_nonneg (f c₀ ^ 2 - f (c₀+1) ^ 2)]
    exact (pow_le_pow_left₀ (norm_nonneg 4 _) h3 4).trans (h8.trans (by linarith))
  refine (sum_le_sum fun t _ => h1 t).trans ?_
  rw [← mul_sum, sum_comm]
  have h2 : ∑ c ∈ range (2^k), ∑ t, norm 4 (columnPart (newLabel Λ w a δ) t (D c)) ^ 4 ≤
      (α * (((1:ℝ)/2)^k)^θ) ^ 4 := (sum_le_sum fun c _ => sum_columnPart_four _ (D c)).trans
    (h k ((Nat.le_mul_of_pos_left _ hw).trans hk) a)
  have h3 := mul_le_mul_of_nonneg_left (cell_decay hr0 (hT i hi) hθ he) hα
  have h5 := pow_le_pow_left₀ (by positivity) h3 4
  have h6 : (2 * 4^θ * α * decay r₀ i e)^4 = 16 * (α * (4^θ * decay r₀ i e))^4 := by ring
  rw [h6]
  have h7 : 0 ≤ (α * (4^θ * decay r₀ i e))^4 := by positivity
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
