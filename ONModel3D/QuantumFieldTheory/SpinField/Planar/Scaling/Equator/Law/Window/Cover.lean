module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Grid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Comparing counts with Lebesgue length by covering an arbitrary set
with grid cells. No measurability of the set is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Set MeasureTheory
open scoped Classical

def enlarge (A : Set ℝ) (r : ℝ) : Set ℝ := {t | ∃ u ∈ A, |u - t| ≤ r}

def length (A : Set ℝ) (t T : ℝ) : ℝ := volume.real (Icc t (t + T) ∩ A)

variable {r T : ℝ}

theorem length_le_count (A : Set ℝ) (hr : 0 < r) (t T : ℝ) :
    length A t T ≤ count (enlarge A r) r t (⌊T / r⌋₊ + 1) * r := by
  let n := ⌊T / r⌋₊ + 1
  let I := (Finset.range n).filter (fun i : ℕ => t + i * r ∈ enlarge A r)
  let W (i : ℕ) := Icc (t + i * r) (t + i * r + r)
  have hsub : Icc t (t + T) ∩ A ⊆ ⋃ i ∈ I, W i := by
    rintro u ⟨⟨h₀, h₁⟩, hu⟩
    let i := ⌊(u - t) / r⌋₊
    have hi : i < n := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith) hr.le))
    have hl : i * r ≤ u - t := (le_div_iff₀ hr).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr h₀) hr.le))
    have hh : u - t < (i + 1 : ℝ) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    have hv : t + i * r ∈ enlarge A r := ⟨u, hu, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hv⟩)
      (show u ∈ W i from ⟨by linarith, by linarith⟩)
  have hfin : (⋃ i ∈ I, W i) ⊆ Icc t (t + n * r) := by
    intro u hu
    obtain ⟨i, hi, h₀, h₁⟩ := mem_iUnion₂.mp hu
    have hi' : (i : ℝ) + 1 ≤ n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans h₀,
      h₁.trans (by linarith only [mul_le_mul_of_nonneg_right hi' hr.le])⟩
  refine (measureReal_mono hsub (measure_ne_top_of_subset hfin measure_Icc_lt_top.ne)).trans
    ((measureReal_biUnion_finset_le I W).trans_eq ?_)
  have he (i : ℕ) : volume.real (W i) = r := by
    unfold W
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hr.le), add_sub_cancel_left]
  rw [count_card]
  simp only [he, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem count_le_length (A : Set ℝ) (hr : 0 < r) (t : ℝ) (n : ℕ) :
    count A r t n * r ≤ length (enlarge A r) t (n * r) := by
  let I := (Finset.range n).filter (fun i : ℕ => t + i * r ∈ A)
  let W (i : ℕ) := Ioc (t + i * r) (t + i * r + r)
  have hstep {i j : ℕ} (h : i < j) : t + i * r + r ≤ t + j * r := by
    have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [mul_le_mul_of_nonneg_right hi hr.le]
  have hd : PairwiseDisjoint (↑I) W := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hstep h)
    · exact (Ioc_disjoint_Ioc_of_le (hstep h)).symm
  have hsub : (⋃ i ∈ I, W i) ⊆ Icc t (t + n * r) ∩ enlarge A r := by
    intro u hu
    obtain ⟨i, hi, h₀, h₁⟩ := mem_iUnion₂.mp hu
    obtain ⟨hin, hiA⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨(le_add_of_nonneg_right (by positivity)).trans h₀.le,
      h₁.trans (hstep (Finset.mem_range.mp hin))⟩, t + i * r, hiA,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine le_trans ?_ (measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne))
  have he (i : ℕ) : volume.real (W i) = r := by
    unfold W
    rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hr.le), add_sub_cancel_left]
  rw [count_card, measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne)]
  simp only [he, Finset.sum_const, nsmul_eq_mul]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
end
