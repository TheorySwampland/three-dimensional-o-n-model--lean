module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Cell

/-! Row and column sums of kernels on parity cells, deficit-mirror.md, L1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {o x y : Site} {d k : ℕ} {b : ℝ} {H : Site → Site → ℝ}

theorem Low.toLocal (h : Low o d k b H) : Local o d b H := by
  refine ⟨h.side, h.support, 0, .inl rfl, fun x y => ?_⟩
  simpa using h.bound x y

theorem Local.nonneg (h : Local o d b H) : 0 ≤ b := by
  obtain ⟨a, _, ha⟩ := h.bound
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.side
  have h₀ := (le_div_iff₀ (by positivity)).1 ((abs_nonneg _).trans (ha o o))
  rwa [zero_mul] at h₀

theorem Local.transpose (h : Local o d b H) : Local o d b fun y x => H x y := by
  obtain ⟨a, he, ha⟩ := h.bound
  exact ⟨h.side, fun x y h' => mem_cell_symm (h.support y x h'), a, he,
    fun x y => by by_cases hxy : x = y <;> simpa [hxy, Ne.symm] using ha y x⟩

theorem Local.zero (h : Local o d b H) (hy : y ∉ cell o d x) : H x y = 0 :=
  not_ne_iff.1 (mt (h.support x y) hy)

theorem Local.abs_le (h : Local o d b H) (x y : Site) :
    |H x y| ≤ (if x = y then 1 else 0) + b / (d:ℝ)^3 := by
  obtain ⟨a, he, ha⟩ := h.bound
  have ht := abs_add_le (if x = y then a else 0) (H x y - if x = y then a else 0)
  rw [add_sub_cancel] at ht
  refine ht.trans (add_le_add ?_ (ha x y))
  rcases he with rfl | rfl <;> split <;> norm_num

theorem Local.row_le (h : Local o d b H) (x : Site) (S : Finset Site) :
    ∑ y ∈ S, |H x y| ≤ 1 + b := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.side
  have hb := h.nonneg
  have e : ∑ y ∈ S, |H x y| = ∑ y ∈ S ∩ cell o d x, |H x y| := by
    refine (sum_subset inter_subset_left fun y hy hy' => ?_).symm
    rw [h.zero (fun he => hy' (mem_inter.2 ⟨hy, he⟩)), abs_zero]
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (sum_le_sum fun y _ => h.abs_le x y).trans ?_
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_cell_self o h.side x), sum_const, nsmul_eq_mul]
  have hc : (#(cell o d x) : ℝ) ≤ (d:ℝ)^3 := by exact_mod_cast card_cell_le o d x
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity)))

theorem Local.col_le (h : Local o d b H) (y : Site) (S : Finset Site) :
    ∑ x ∈ S, |H x y| ≤ 1 + b := h.transpose.row_le y S

theorem Local.sum_cell (h : Local o d b H) {S : Finset Site} (hS : cell o d x ⊆ S) (f : Site → ℝ) :
    ∑ y ∈ cell o d x, H x y * f y = ∑ y ∈ S, H x y * f y :=
  sum_subset hS fun y _ hy => by rw [h.zero hy, zero_mul]

theorem High.kill_const (h : High o d k b H) (hk : 0 < k) (x : Site) :
    ∑ y ∈ cell o d x, H x y = 0 := by
  simpa using h.kill x (fun _ => 0) (fun _ => hk)

theorem High.zero_of_one (h : High o 1 k b H) (hk : 0 < k) (x y : Site) : H x y = 0 := by
  by_cases hy : y = x
  · subst y
    simpa only [cell_one, sum_singleton] using h.kill_const hk x
  · exact h.toLocal.zero (by rwa [cell_one, mem_singleton])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
