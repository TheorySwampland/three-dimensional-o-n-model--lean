module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Estimate
import Mathlib.Tactic

/-! The marked column bound of center/column.md (1) with a squared
logarithm, for the original law and for arbitrary exact records. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Filter LeeYang Moderate.Compare
open LayerBridge.Capacity (mean_le)
open Large.Plane (energy)
open Column (mag spread read)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : V → ℝ} {U : (V → Spin N) → ℝ}

variable (h : Easy hab J g U) (u v : E → V)
include h

theorem column (hc : ∀ i, 0 ≤ c i) (j : V) :
    let L := mean (energy a u v J g U)
    ∑ i, c i * triple L a b i j ≤ constant * mag L a j * (1 + Real.log (1 / mag L a j)) ^ 2 *
      Real.sqrt (L (projection c a) ^ 2 + spread L b c) := by
  intro L
  have hj : 0 ≤ mag L a j := first_nonneg h u v j
  rcases hj.eq_or_lt with hj | hj
  · rw [← hj, mul_zero, zero_mul, zero_mul]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hc i) ((Marked.triple_le h u v i j).trans_eq hj.symm)
  have hm : mag L a j ≤ 1 := by
    unfold L mag
    rw [← mean_magnet h]
    exact mean_le (h.continuous_energy u v) (continuous_magnet u v _)
      fun σ => Column.magnet_le_one a b u v J g σ j
  let K := Real.log (1 / mag L a j)
  have hK : 0 ≤ K := Real.log_nonneg ((le_div_iff₀ hj).mpr (by simpa using hm))
  have he : Real.exp (-K) = mag L a j := by
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hj), one_div, inv_inv]
  let A := constant * mag L a j * (1 + K) ^ 2
  let Q := L (projection c a) ^ 2 + spread L b c
  have hQ : 0 ≤ Q := add_nonneg (sq_nonneg _) (Column.spread_nonneg _ _ _)
  have hA : 0 < A := mul_pos (mul_pos constant_pos hj) (by positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  let R := Real.sqrt Q + ε / A
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos hε hA)
  have hb : Q ≤ R ^ 2 := (Real.sq_sqrt hQ).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (div_pos hε hA).le) _)
  refine (estimate h u v hc j hR hK he.symm.le hb).trans_eq ?_
  rw [he]
  change A * (Real.sqrt Q + ε / A) = A * Real.sqrt Q + ε
  rw [mul_add, mul_div_cancel₀ _ hA.ne']

variable [DecidableEq V]

theorem look_column (S : Finset V) (σ : V → Spin N) (hc : ∀ i, 0 ≤ c i) (j : V) :
    let L := read hab (energy a u v J g U) S σ
    ∑ i, c i * triple L a b i j ≤ constant * mag L a j * (1 + Real.log (1 / mag L a j)) ^ 2 *
      Real.sqrt (L (projection c a) ^ 2 + spread L b c) := by
  intro L
  obtain ⟨P,hP,ht⟩ := h.exists_limit u v S σ
  let M n := mean (energy a u v J g (P n))
  have hm : Tendsto (fun n => mag (M n) a j) atTop (𝓝 (mag L a j)) :=
    ht _ (continuous_coord j a)
  have hh (i) : Tendsto (fun n => triple (M n) a b i j) atTop (𝓝 (triple L a b i j)) :=
    ht _ (((continuous_coord i a).mul (continuous_coord i b)).mul (continuous_coord j b))
  have hj : 0 ≤ mag L a j := look_first_nonneg h u v S σ j
  rcases hj.eq_or_lt with hj | hj
  · rw [← hj, mul_zero, zero_mul, zero_mul]
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) ?_
    exact (le_of_tendsto_of_tendsto' (hh i) hm
      (fun n => Marked.triple_le (hP n) u v i j)).trans_eq hj.symm
  have hs : Tendsto (fun n => spread (M n) b c) atTop (𝓝 (spread L b c)) :=
    ht _ ((continuous_projection c b).pow 2)
  have hx := ht _ (continuous_projection c a)
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).div hm hj.ne'
  have hk := ((hl.log (one_div_pos.mpr hj).ne').const_add 1).pow 2
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun i _ => (hh i).const_mul (c i))
    (((hm.const_mul constant).mul hk).mul (((hx.pow 2).add hs).sqrt))
    (fun n => column (hP n) u v hc j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
