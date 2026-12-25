module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The transverse Fejér weight of non-gaussianity/reconnect/prefix.md (7): a
summable function on the plane whose finite translation forms are nonnegative
has nonnegative total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter
open scoped Topology

/-- The square with `n` sites on a side. -/
def tile (n : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0:ℤ) n ×ˢ Finset.Ico (0:ℤ) n

/-- The number of sites of a finite set that a translation keeps in it. -/
def kept (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ) : ℕ := (S.filter fun y => z + y ∈ S).card

theorem tile_card (n : ℕ) : (tile n).card = n * n := by
  simp [tile,Finset.card_product,Int.card_Ico]

theorem kept_le (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ) : kept S z ≤ S.card :=
  Finset.card_filter_le _ _

theorem kept_tile (n : ℕ) (z : ℤ × ℤ) :
    kept (tile n) z = (n - z.1.natAbs) * (n - z.2.natAbs) := by
  have he : (tile n).filter (fun y => z + y ∈ tile n) =
      Finset.Ico (max 0 (-z.1)) (min (n:ℤ) (n-z.1)) ×ˢ
        Finset.Ico (max 0 (-z.2)) (min (n:ℤ) (n-z.2)) := by
    ext x
    simp only [tile,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,
      Prod.snd_add,max_le_iff,lt_min_iff]
    omega
  rw [kept,he,Finset.card_product,Int.card_Ico,Int.card_Ico]
  congr 1 <;> omega

theorem kept_limit (z : ℤ × ℤ) :
    Tendsto (fun n : ℕ => (kept (tile n) z : ℝ) / ((tile n).card : ℝ)) atTop (𝓝 1) := by
  have h (a : ℕ) : Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hl := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_const_nhds (x := (a:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (a+1)] with n hn
    have hp : (n:ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    rw [Nat.cast_sub (by omega),sub_div,div_self hp]
  have hl := (h z.1.natAbs).mul (h z.2.natAbs)
  rw [one_mul] at hl
  refine hl.congr fun n => ?_
  rw [kept_tile,tile_card,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

variable {φ : ℤ × ℤ → ℝ}

/-- A translation form counts the kept sites. -/
theorem form_kept (hφ : Summable φ) (S : Finset (ℤ × ℤ)) :
    ∑ y ∈ S, ∑ z ∈ S, φ (y - z) = ∑' w, φ w * kept S w := by
  have hz (z : ℤ × ℤ) : ∑ y ∈ S, φ (y - z) = ∑' w, if w + z ∈ S then φ w else 0 := by
    rw [← (Equiv.subRight z).tsum_eq,tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      simp [hy]
    · intro y hy
      simp [hy]
  have hs (z : ℤ × ℤ) : Summable fun w => if w + z ∈ S then φ w else 0 := by
    refine Summable.of_norm_bounded hφ.abs fun w => ?_
    split_ifs
    · exact le_rfl
    · simp
  rw [Finset.sum_comm,Finset.sum_congr rfl fun z _ => hz z,← Summable.tsum_finsetSum fun z _ => hs z]
  refine tsum_congr fun w => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,kept]

/-- The total is the limit of the translation forms of large squares. -/
theorem total_nonneg (hφ : Summable φ)
    (h : ∀ S : Finset (ℤ × ℤ), 0 ≤ ∑ y ∈ S, ∑ z ∈ S, φ (y - z)) : 0 ≤ ∑' y, φ y := by
  have hl : Tendsto (fun n : ℕ => ∑' w, φ w * ((kept (tile n) w : ℝ) / ((tile n).card : ℝ)))
      atTop (𝓝 (∑' w, φ w)) := by
    refine tendsto_tsum_of_dominated_convergence hφ.abs (fun w => ?_)
      (Eventually.of_forall fun n w => ?_)
    · simpa only [mul_one] using (kept_limit w).const_mul (φ w)
    · rw [Real.norm_eq_abs,abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast kept_le _ _) (by positivity)
  refine ge_of_tendsto' hl fun n => ?_
  simp only [← mul_div_assoc]
  rw [tsum_div_const,← form_kept hφ]
  exact div_nonneg (h _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
