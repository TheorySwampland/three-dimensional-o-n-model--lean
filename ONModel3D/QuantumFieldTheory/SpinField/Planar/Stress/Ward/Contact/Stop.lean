module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Scale
public import Mathlib.Algebra.Order.Field.GeomSum

/-! Stop the geometric sum just above the point splitting width. The
innermost ball only needs a vanishing signed limit, with no rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

variable {F : ℝ → ℕ → ℝ} {C δ h : ℝ} {j m : ℕ}

def ShellStep (F : ℝ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ j : ℕ, 8*shellSize j ≤ farther (shellSize j) →
    |F (4*shellSize j*q) j - F (4*shellSize j*q) (j+1)| ≤ C * gain (shellSize j)

def InnerLimit (F : ℝ → ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : ℕ,
    2*shellSize j ≤ d*h → |F h j| < ε

theorem ShellStep.uniform (hs : ShellStep F C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop, ∀ h : ℝ, 0 < h → h/δ ≤ shellSize j →
      |F h j - F h (j+1)| ≤ C * gain (shellSize j) := by
  obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨δ,hδ,?_⟩
  filter_upwards [farther_eventually] with j hj h hh he
  have hu := shellSize_pos j
  have hq : 0 < h/(4*shellSize j) := by positivity
  have hq' : dist (h/(4*shellSize j)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hq, div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at he
    nlinarith
  have hmem : h/(4*shellSize j) ∈ Metric.ball (0:ℝ) δ ∩ Set.Ioi 0 := ⟨hq',hq⟩
  have hp := ht hmem j hj
  rw [mul_div_cancel₀ _ (by positivity : (4*shellSize j) ≠ 0)] at hp
  exact hp

private theorem telescope (hC : 0 ≤ C) (hjm : j ≤ m)
    (hs : ∀ i, j ≤ i → i < m → |F h i - F h (i+1)| ≤ C * gain (shellSize i)) :
    |F h j - F h m| ≤ C * (gain (shellSize j) / (1 - (1/2:ℝ)^(1/40:ℝ))) := by
  rw [abs_sub_comm, ← Finset.sum_Ico_sub (F h) hjm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hp := geom_sum_Ico_le_of_lt_one (m := j) (n := m)
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (1/40))
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  rw [gain, shellSize_power]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← shellSize_power, abs_sub_comm]
  exact hs i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2

theorem ShellStep.tail (hs : ShellStep F C) (hC : 0 ≤ C) (hi : InnerLimit F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, |F h j| < ε := by
  obtain ⟨δ,hδ,ht⟩ := hs.uniform
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 ht
  have hg := ((shell_power_zero (by norm_num : (0:ℝ) < 1/40)).div_const
    (1 - (1/2:ℝ)^(1/40:ℝ))).const_mul C
  rw [zero_div, mul_zero] at hg
  intro ε hε
  filter_upwards [eventually_ge_atTop j₀, hg.eventually_lt_const (half_pos hε)] with j hj he
  have hu : 0 < shellSize j * δ := mul_pos (shellSize_pos _) hδ
  filter_upwards [self_mem_nhdsWithin, hi (4/δ) (by positivity) (ε/2) (half_pos hε),
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)] with h hh hm hsmall
  have hh' : 0 < h/δ := div_pos hh hδ
  have hle := (div_le_iff₀ hδ).mpr hsmall.le
  obtain ⟨m,hm',hm''⟩ := exists_nat_pow_near_of_lt_one hh' (hle.trans (shellSize_le_one j))
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  change shellSize (m+1) < h/δ at hm'
  change h/δ ≤ shellSize m at hm''
  have hjm : j ≤ m := le_of_not_gt fun h => (not_le.mpr hm') (hle.trans (shellSize_anti h))
  have hsum := telescope (F := F) (h := h) hC hjm fun i hi' him =>
    hj₀ _ (hj.trans hi') _ hh (hm''.trans (shellSize_anti him.le))
  have hlast : 2*shellSize m ≤ 4/δ*h := by
    rw [shellSize_succ] at hm'
    rw [show 4/δ*h = 4*(h/δ) by ring]
    linarith
  calc
    |F h j| ≤ |F h j - F h m| + |F h m| := abs_sub_abs_le_abs_sub _ _ |>
      sub_le_iff_le_add.mp
    _ < ε/2 + ε/2 := add_lt_add (hsum.trans_lt he) (hm _ hlast)
    _ = ε := add_halves ε

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
