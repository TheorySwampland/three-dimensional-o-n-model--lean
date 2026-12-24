module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Profile

/-! The limit of a monotone density as vanishing angles are approached
through positive values. The extension is defined on the closed period cube
away from zero, keeps the inverse-square bound, and keeps the comparison
whenever no new vanishing angle appears. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open Filter Set Real
open scoped Topology

/-- Absolute angles raised to a positive floor. -/
def lift (t : ℝ) (k : Momentum) : Momentum := fun i => max |k i| t

/-- A sequence of floors decreasing to zero. -/
def floor (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem floor_pos (n : ℕ) : 0 < floor n := by unfold floor; positivity

theorem floor_le_one (n : ℕ) : floor n ≤ 1 := by
  unfold floor
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

theorem floor_antitone : Antitone floor := fun _ _ h => one_div_le_one_div_of_le (by positivity)
  (by gcongr)

theorem floor_tendsto : Tendsto floor atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Extend a density from positive angles to all momenta. -/
def extend (f : Momentum → ℝ) (k : Momentum) : ℝ := ⨆ n : ℕ, f (lift (floor n) k)

theorem abs_le_of_mem {k : Momentum} (hk : k ∈ zone) (i : Fin 3) : |k i| ≤ π :=
  abs_le.mpr ⟨hk.1 i,hk.2 i⟩

theorem lift_mem {k : Momentum} (hk : k ∈ zone) (n : ℕ) : lift (floor n) k ∈ octant := fun i =>
  ⟨lt_max_of_lt_right (floor_pos n),
    max_le (abs_le_of_mem hk i) ((floor_le_one n).trans (by linarith [two_le_pi]))⟩

/-- A coordinate of largest modulus controls the Euclidean length. -/
theorem exists_top (k : Momentum) (hk : k ≠ 0) :
    ∃ i, 0 < |k i| ∧ (∀ j, |k j| ≤ |k i|) ∧ momentumSq k ≤ 3 * |k i| ^ 2 := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => |k j|) Finset.univ_nonempty
  have hi' (j) := hi j (Finset.mem_univ j)
  refine ⟨i,(abs_nonneg _).lt_of_ne fun h => hk (funext fun j => ?_),hi',?_⟩
  · exact abs_nonpos_iff.mp ((hi' j).trans_eq h.symm)
  · calc
      momentumSq k ≤ ∑ _ : Fin 3, |k i| ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi' j) 2
      _ = _ := by simp

namespace Profile

variable {f : Momentum → ℝ} {B : ℝ} (h : Profile f B)
include h

theorem lift_bound {k : Momentum} (hk : k ∈ zone) {i : Fin 3} (hi : 0 < |k i|) (n : ℕ) :
    f (lift (floor n) k) ≤ B / (|k i| / π) ^ 2 := by
  refine h.bound _ (lift_mem hk n) _ ⟨by positivity,?_⟩ ⟨i,?_⟩
  · exact (div_le_one pi_pos).mpr (abs_le_of_mem hk i)
  · exact (div_le_self hi.le (by linarith [two_le_pi])).trans (le_max_left _ _)

theorem lift_bdd {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) :
    BddAbove (range fun n => f (lift (floor n) k)) := by
  obtain ⟨i,hi,_⟩ := exists_top k h0
  exact ⟨_,forall_mem_range.mpr (h.lift_bound hk hi)⟩

theorem lift_monotone {k : Momentum} (hk : k ∈ zone) :
    Monotone fun n => f (lift (floor n) k) := fun _ _ hmn =>
  h.antitone (lift_mem hk _) (lift_mem hk _) fun _ => max_le_max le_rfl (floor_antitone hmn)

theorem tendsto_extend {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) :
    Tendsto (fun n => f (lift (floor n) k)) atTop (𝓝 (extend f k)) :=
  tendsto_atTop_ciSup (h.lift_monotone hk) (h.lift_bdd hk h0)

theorem extend_nonneg (k : Momentum) : 0 ≤ extend f k := Real.iSup_nonneg fun _ => h.nonneg _

theorem extend_eq {k : Momentum} (hk : k ∈ zone) (h0 : ∀ i, k i ≠ 0) :
    extend f k = f fun i => |k i| := by
  have hn : k ≠ 0 := fun e => h0 0 (congrFun e 0)
  refine tendsto_nhds_unique (h.tendsto_extend hk hn) (tendsto_const_nhds.congr' ?_)
  have he : ∀ᶠ n in atTop, ∀ i, floor n < |k i| := eventually_all.mpr fun i =>
    floor_tendsto.eventually_lt_const (abs_pos.mpr (h0 i))
  filter_upwards [he] with n hn
  exact congrArg f (funext fun i => (max_eq_left (hn i).le).symm)

/-- The extension is at most a multiple of the inverse squared momentum. -/
theorem extend_bound {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) :
    momentumSq k * extend f k ≤ 3 * π ^ 2 * B := by
  obtain ⟨i,hi,_,hs⟩ := exists_top k h0
  have he : extend f k ≤ B / (|k i| / π) ^ 2 := ciSup_le (h.lift_bound hk hi)
  calc
    _ ≤ (3 * |k i| ^ 2) * (B / (|k i| / π) ^ 2) :=
      mul_le_mul hs he (h.extend_nonneg k) (by positivity)
    _ = _ := by field_simp

/-- The comparison passes to the limit if vanishing angles stay zero. -/
theorem extend_compare {k l : Momentum} (hk : k ∈ zone) (hl : l ∈ zone) (hk0 : k ≠ 0) (hl0 : l ≠ 0)
    (hz : ∀ i, k i = 0 → l i = 0) :
    extend f k ≤ extend f l * ∏ i, max 1 (|l i| / |k i|) ^ 2 := by
  refine le_of_tendsto_of_tendsto' (h.tendsto_extend hk hk0)
    ((h.tendsto_extend hl hl0).mul_const _) fun n => ?_
  refine (h.compare _ (lift_mem hk n) _ (lift_mem hl n)).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_)
      (h.nonneg _))
  refine pow_le_pow_left₀ (by positivity) (max_le (le_max_left _ _) ?_) 2
  have hp := floor_pos n
  change max |l i| (floor n) / max |k i| (floor n) ≤ _
  rw [div_le_iff₀ (lt_max_of_lt_right hp)]
  refine max_le ?_ ((le_max_right _ _).trans
    (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
  by_cases hi : k i = 0
  · rw [hz i hi,abs_zero]
    positivity
  · refine (div_mul_cancel₀ |l i| (abs_ne_zero.mpr hi)).ge.trans ?_
    exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) (by positivity)

end Profile

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
