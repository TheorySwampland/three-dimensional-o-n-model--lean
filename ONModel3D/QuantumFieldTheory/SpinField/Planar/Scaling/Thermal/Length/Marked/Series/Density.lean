module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Block
import Mathlib.Analysis.SpecificLimits.Normed

/-! Embedding a dense interval of new records in the middle of a
dyadic block, with room at both ends for every fixed translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Filter NonGaussian.Budget
open IntegerCharge.Growth.History (count)
open Return (middle)
open scoped Topology

def start (n s : ℕ) : ℕ := n - (4 * 8^s + 2*s + 2)

def roots (n : ℕ → ℕ) (x : ℕ → ℕ → ℝ) (p : ℝ) : Set ℕ :=
  {k | k ∈ middle ∧
    let s := Nat.log 8 k
    start (n s) s + k ∈ indices (x s) p}

variable {a p C M : ℝ} {x : ℕ → ℕ → ℝ} {n : ℕ → ℕ}

private theorem discard (ha : 0 < a) (C M : ℝ) :
    ∀ᶠ s : ℕ in atTop, M + (2 + C) * (2*s + 3) ≤ a * (8 : ℝ)^s := by
  have h₁ : Tendsto (fun s : ℕ => (s : ℝ) / (8:ℝ)^s) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1
      (by norm_num : (1:ℝ) < 8)
  have h₂ : Tendsto (fun s : ℕ => (M + (2+C)*3) / (8:ℝ)^s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := h₂.add (h₁.const_mul ((2+C)*2))
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually_le_const ha] with s hs
  rw [← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)] at hs
  linarith only [hs]

theorem transferred (x : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (p : ℝ) (s : ℕ) :
    count (indices (x s) p) (start (n s) s + 2*8^s) (start (n s) s + 4*8^s) ≤
      count (roots n x p) 0 (4 * 8^s) := by
  classical
  unfold count
  let v := start (n s) s
  refine Finset.card_le_card_of_injOn (fun j => j - v) ?_ ?_
  · intro j hj
    obtain ⟨hj,hmem⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    change v + 2 * 8^s ≤ j at hl
    change j < v + 4 * 8^s at hu
    have he : Nat.log 8 (j - v) = s :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    change j - v ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,?_,?_⟩
    · exact ⟨s,by omega,by omega⟩
    · change start (n (Nat.log 8 (j-v))) (Nat.log 8 (j-v)) + (j-v) ∈
        indices (x (Nat.log 8 (j-v))) p
      rw [he, Nat.add_sub_of_le (show v ≤ j by omega)]
      exact hmem
  · intro i hi j hj he
    have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
    have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
    change i - v = j - v at he
    unfold v at he
    omega

theorem dense (ha : 0 < a) (hp : 0 ≤ p) (hg : ∀ s, Growth (x s) C)
    (hn : ∀ s, 4*8^s + 2*s + 2 ≤ n s)
    (hr : ∀ s, ∀ i ≤ n s,
      x s i - (p+a) * i ≤ x s (n s) - (p+a) * n s + M) :
    IntegerCharge.Growth.Return.Dense (roots n x p) := by
  have hC := (hg 0).nonneg
  refine ⟨a / ((2+C)*4), by positivity, frequently_atTop.mpr fun m => ?_⟩
  obtain ⟨s,hs,he⟩ := ((eventually_ge_atTop m).and (discard ha C M)).exists
  have hw : s < 8^s := Nat.lt_pow_self (by decide)
  let v := start (n s) s
  let i := v + 2 * 8^s - 1
  let j := v + 4 * 8^s - 1
  have hn' : n s = v + (4*8^s + 2*s + 2) := (Nat.sub_add_cancel (hn s)).symm
  have hl := count_lower (hg s) hp ha (hr s) (by unfold i j; omega : i ≤ j)
    (by unfold j; omega)
  have hi : i + 1 = v + 2 * 8^s := by unfold i; omega
  have hj : j + 1 = v + 4 * 8^s := by unfold j; omega
  rw [hi,hj] at hl
  have hx : (n s : ℝ) - i = 2 * (8:ℝ)^s + 2*s + 3 := by
    rw [← Nat.cast_sub (show i ≤ n s by omega)]
    exact_mod_cast (show n s - i = 2*8^s + 2*s + 3 by omega)
  have hy : (n s : ℝ) - j = 2*s + 3 := by
    rw [← Nat.cast_sub (show j ≤ n s by omega)]
    exact_mod_cast (show n s - j = 2*s+3 by omega)
  rw [hx,hy] at hl
  refine ⟨4*8^s,by omega,?_⟩
  refine le_trans ?_ (Nat.cast_le.mpr (transferred x n p s))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  push_cast
  unfold v at hl
  linarith only [hl,he,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) s),ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
