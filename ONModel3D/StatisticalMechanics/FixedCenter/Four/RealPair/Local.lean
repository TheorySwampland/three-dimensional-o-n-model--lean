module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Pendant
import Mathlib.Tactic

/-! Comparison under replacement of one pendant spin. The signed
pair can decrease by at most the squared new amplitude and a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V] {N : ℕ+} {J : V → V → ℝ}
  {i x : V} {h : V → SpinSpace N} {y z : V → SpinSpace N} {r q : V → ℝ}

private theorem mul_unit {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv

private theorem inner_unit {u v : SpinSpace N} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |⟪u, v⟫_ℝ| ≤ 1 :=
  (abs_real_inner_le_norm u v).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hv)

theorem pair_change (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hix : i ≠ x) (hj : ∀ v, J i v = if v = x then 1 else 0) (k : V)
    (hr : ∀ v, |r v| ≤ 1) (hq : ∀ v, |q v| ≤ 1) (he : ∀ v, v ≠ i → r v = q v) :
    q i ^ 2 * Wick.pair J i k r ≤ Real.exp 2 * Wick.pair J i k q := by
  have hu : r i ^ 2 * gain i k (r i * r x) ≤ Real.exp 2 * gain i k (q i * q x) := by
    have ha : r i ^ 2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) (hr i) (n := 2)
    have hgr := gain_bounds i k (mul_unit (hr i) (hr x))
    have hgq := gain_bounds i k (mul_unit (hq i) (hq x))
    exact (mul_le_of_le_one_left (zero_le_one.trans hgr.1) ha).trans
      (hgr.2.trans ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le hgq.1)))
  rw [pair_pendant hJ hix hj, pair_pendant hJ hix hj, leg_congr hix he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (leg_nonneg hJ hJ0 i k x q)) (sq_nonneg (q i))).trans_eq ?_
  ring

theorem action_change (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (hh : ‖h i‖ ≤ 1)
    (hy : ∀ v, ‖y v‖ ≤ 1) (hz : ∀ v, ‖z v‖ ≤ 1) (he : ∀ v, v ≠ i → y v = z v) :
    action J h y ≤ 4 + action J h z := by
  have hc := cut_congr (J := J) he (fun u v => ⟪u, v⟫_ℝ)
  have hf : ∑ u ∈ Finset.univ.erase i, ⟪h u, y u⟫_ℝ =
      ∑ u ∈ Finset.univ.erase i, ⟪h u, z u⟫_ℝ :=
    Finset.sum_congr rfl fun u hu => by rw [he u (Finset.ne_of_mem_erase hu)]
  rw [action_split hJ hix hj, action_split hJ hix hj, hc, hf]
  linarith only [(abs_le.mp (inner_unit (hy i) (hy x))).2, (abs_le.mp (inner_unit hh (hy i))).2,
    (abs_le.mp (inner_unit (hz i) (hz x))).1, (abs_le.mp (inner_unit hh (hz i))).1]

theorem body_change (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (hh : ‖h i‖ ≤ 1)
    (hy : ∀ v, ‖y v‖ ≤ 1) (hz : ∀ v, ‖z v‖ ≤ 1) (he : ∀ v, v ≠ i → y v = z v) (b : Fin N) :
    body J h b y ≤ 6 + body J h b z := by
  have hc : ∀ j, j ≠ i → coord b y j = coord b z j := fun j hj => by rw [coord, coord, he j hj]
  have hb {t : V → SpinSpace N} (ht : ∀ v, ‖t v‖ ≤ 1) (v : V) : |coord b t v| ≤ 1 := by
    rw [coord, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (t v) b).trans (ht v)
  rw [body, body, energy_split hJ hix hj, energy_split hJ hix hj, energy_congr hc]
  linarith only [action_change hJ hix hj hh hy hz he,
    (abs_le.mp (mul_unit (hb hy i) (hb hy x))).1, (abs_le.mp (mul_unit (hb hz i) (hb hz x))).2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
