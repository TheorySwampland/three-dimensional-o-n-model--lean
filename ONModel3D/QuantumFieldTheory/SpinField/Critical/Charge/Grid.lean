module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.FallingLimit
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Equal-length cells for the discrete degree reduction. The grid has
N+1 cells and its labels sample the closed interval at multiples of 1/N. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Set MeasureTheory Filter
open scoped Topology

def sample (N : ℕ) (x : ℝ) : ℕ := ⌊x * ((N : ℝ)+1)⌋₊

theorem sample_measurable (N : ℕ) : Measurable (sample N) :=
  (measurable_id.mul_const ((N : ℝ)+1)).nat_floor

theorem sample_le {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (N : ℕ) : sample N x ≤ N := by
  apply Nat.le_of_lt_succ
  rw [sample,Nat.floor_lt (mul_nonneg hx.1 (by positivity))]
  push_cast
  simpa using (mul_lt_mul_of_pos_right hx.2 (show 0 < (N : ℝ)+1 by positivity))

def bin (N l : ℕ) : Set ℝ :=
  Ico ((l : ℝ) / (N+1 : ℝ)) (((l : ℝ)+1) / (N+1 : ℝ))

theorem mem_bin {x : ℝ} (hx : 0 ≤ x) (N l : ℕ) : x ∈ bin N l ↔ sample N x = l := by
  have h : 0 < (N : ℝ)+1 := by positivity
  rw [sample,Nat.floor_eq_iff (mul_nonneg hx h.le),bin,mem_Ico,div_le_iff₀ h,lt_div_iff₀ h]

theorem bin_subset {N l : ℕ} (h : l ≤ N) : bin N l ⊆ Ico (0 : ℝ) 1 := by
  apply Ico_subset_Ico (by positivity)
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.add_le_add_right h 1

theorem integral_bin (N : ℕ) {l : ℕ} (hl : l ≤ N) (v : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, (bin N l).indicator (fun _ => v) x) = v / ((N : ℝ)+1) := by
  have hm : MeasurableSet (bin N l) := measurableSet_Ico
  rw [setIntegral_indicator hm,inter_eq_right.mpr (bin_subset hl),setIntegral_const,bin,
    Real.volume_real_Ico,← sub_div,add_sub_cancel_left,max_eq_left (by positivity),smul_eq_mul]
  ring

theorem integral_sample (N : ℕ) (v : ℕ → ℝ) :
    (∫ x in Ico (0 : ℝ) 1, v (sample N x)) =
      (∑ l ∈ Finset.range (N+1), v l) / ((N : ℝ)+1) := by
  let h := fun l => (bin N l).indicator (fun _ => v l)
  have he : EqOn (fun x => v (sample N x))
      (fun x => ∑ l ∈ Finset.range (N+1), h l x) (Ico (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [Finset.sum_eq_single_of_mem (sample N x)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (sample_le hx _)))]
    · exact (indicator_of_mem ((mem_bin hx.1 N _).mpr rfl) (fun _ => v (sample N x))).symm
    · intro l _ hl
      exact indicator_of_notMem (fun h => hl ((mem_bin hx.1 N _).mp h).symm) (fun _ => v l)
  rw [setIntegral_congr_fun measurableSet_Ico he,integral_finsetSum,Finset.sum_div]
  · exact Finset.sum_congr rfl fun l hl =>
      integral_bin N (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) _
  · exact fun l _ => (integrable_const (v l)).indicator measurableSet_Ico

theorem tendsto_sample {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => (sample N x : ℝ) / N) atTop (𝓝 x) := by
  have ht (c : ℝ) : Tendsto (fun N : ℕ => (x * ((N : ℝ)+1) + c) / N) atTop (𝓝 x) := by
    have hz := (tendsto_const_nhds (x := x+c)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h : Tendsto (fun N : ℕ => x * ((N : ℝ) / N) + (x+c) / N) atTop (𝓝 x) := by
      simpa using (tendsto_self_ratio.const_mul x).add hz
    apply h.congr'
    exact Eventually.of_forall fun _ => by ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (ht (-1)) (ht 0)
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Nat.sub_one_lt_floor _).le
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [add_zero]
    exact Nat.floor_le (mul_nonneg hx (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
