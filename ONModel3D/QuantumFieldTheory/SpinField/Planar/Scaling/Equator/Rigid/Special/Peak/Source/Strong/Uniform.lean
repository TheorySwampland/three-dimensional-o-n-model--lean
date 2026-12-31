module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform coefficient bounds turn eventual bounds at fixed real tests into an eventual bound over the whole test interval. The lattice can therefore be chosen after every degree in the interpolation has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter Real Set
open scoped Topology
open scoped Classical

open Expansion (Series remainder interpolation)

variable {f : ℝ → ℝ} {u : Ultrafilter ℕ} {K E t s h : ℝ}

theorem fluctuation (h : Series K f) (ht : |t| ≤ 1/2) (hs : |s| ≤ 1/2) (n : ℕ) :
    |f t - f s| ≤ 4*K*(1/2)^n + ∑ j ∈ Finset.range n, K*|t^j - s^j| := by
  obtain ⟨c,hc,he⟩ := h
  let p (x : ℝ) := ∑ j ∈ Finset.range n, c j * x^j
  have hK := (abs_nonneg _).trans (hc 0)
  have hr (x) (hx : |x| ≤ 1/2) : |f x - p x| ≤ 2*K*(1/2)^n := by
    have hh := remainder (f := f) one_pos hK
      (by simpa using hc : ∀ j, |c j * (1:ℝ)^j| ≤ K) (he x (by linarith only [hx])) hx n
    rw [div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity))
  have hd : |p t - p s| ≤ ∑ j ∈ Finset.range n, K*|t^j - s^j| := by
    rw [show p t - p s = ∑ j ∈ Finset.range n, (c j*t^j - c j*s^j) from
      (Finset.sum_sub_distrib ..).symm]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)
  rw [show f t - f s = (f t-p t) - (f s-p s) + (p t - p s) by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans
    ((add_le_add (hr t ht) (hr s hs)).trans_eq (by ring))) hd)

theorem uniform_tests {F : ℕ → ℝ → ℝ}
    (hf : ∀ᶠ i in u, Series K (F i)) (hE : 0 < E)
    (ht : ∀ t : ℝ, |t| ≤ 1/2 → ∀ᶠ i in u, |F i t| ≤ E) :
    ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1/2 → |F i t| ≤ 2*E := by
  have hw (i : ℕ) : ∃ t : ℝ, |t| ≤ 1/2 ∧ (|F i t| ≤ 2*E →
      ∀ s : ℝ, |s| ≤ 1/2 → |F i s| ≤ 2*E) := by
    by_cases h : ∀ s : ℝ, |s| ≤ 1/2 → |F i s| ≤ 2*E
    · exact ⟨0,by norm_num,fun _ => h⟩
    push Not at h
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,hs,fun h' => (he.not_ge h').elim⟩
  choose t ht' hw' using hw
  have hc : ∀ᶠ i in u, t i ∈ Icc (-(1/2:ℝ)) (1/2) :=
    .of_forall fun i => abs_le.mp (ht' i)
  obtain ⟨s,hs,h⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map t) hc
  have hz : Tendsto t u (𝓝 s) := h
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (4*K)).eventually_le_const
    (show 4*K*0 < E/2 by linarith only [hE])).exists
  have hi : Tendsto (fun i => ∑ j ∈ Finset.range n, K*|t i^j - s^j|) u (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.range n)
      (fun j _ => (((hz.pow j).sub_const (s^j)).abs.const_mul K)))
  filter_upwards [hf,ht s (abs_le.mpr hs),hi.eventually_le_const (half_pos hE)] with i a b c
  apply hw'
  have hp := fluctuation a (ht' i) (abs_le.mpr hs) n
  linarith only [hp,b,c,hn,abs_sub_abs_le_abs_sub (F i (t i)) (F i s)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
