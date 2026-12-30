module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A lower bound on progress when either branch advances uniformly
and their values are comparable at a switch. One crossing suffices
even if the sign changes more than once. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set

variable {t u r : ℝ} {a b s : ℝ → ℝ}

private theorem rise_one (hr : 0 ≤ r) (htu : t ≤ u)
    (h : a t + (u-t)*r ≤ a u) :
    min (2*a t) (a t/2) + (u-t)*r/2 ≤ a u := by
  have hp : min (2*a t) (a t/2) ≤ a t := by
    linarith only [min_le_left (2*a t) (a t/2),min_le_right (2*a t) (a t/2)]
  linarith only [hp,h,mul_nonneg (sub_nonneg.mpr htu) hr]

private theorem rise_two {k : ℝ} (hr : 0 ≤ r) (hk : k ∈ Icc t u)
    (h₁ : a t + (k-t)*r ≤ a k) (h₂ : b k + (u-k)*r ≤ b u)
    (h₃ : min (2*a k) (a k/2) ≤ b k) :
    min (2*a t) (a t/2) + (u-t)*r/2 ≤ b u := by
  have ht := mul_nonneg (sub_nonneg.mpr hk.1) hr
  have hu := mul_nonneg (sub_nonneg.mpr hk.2) hr
  rcases min_le_iff.mp h₃ with h|h
  · linarith only [h₁,h₂,h,ht,hu,min_le_left (2*a t) (a t/2)]
  · linarith only [h₁,h₂,h,hu,min_le_right (2*a t) (a t/2)]

theorem rise (hr : 0 ≤ r) (htu : t ≤ u) (hs : ContinuousOn s (Icc t u))
    (ha : ∀ i ∈ Icc t u, ∀ j ∈ Icc t u, i ≤ j → a i + (j-i)*r ≤ a j)
    (hb : ∀ i ∈ Icc t u, ∀ j ∈ Icc t u, i ≤ j → b i + (j-i)*r ≤ b j)
    (hc : ∀ k ∈ Icc t u, s k = 0 →
      min (2*a k) (a k/2) ≤ b k ∧ min (2*b k) (b k/2) ≤ a k) :
    let x := if s t ≤ 0 then a t else b t
    min (2*x) (x/2) + (u-t)*r/2 ≤ if s u ≤ 0 then a u else b u := by
  have ht := left_mem_Icc.mpr htu
  have hu := right_mem_Icc.mpr htu
  dsimp only
  by_cases h : s t ≤ 0
  · rw [ite_eq_left h]
    split
    · exact rise_one hr htu (ha _ ht _ hu htu)
    rename_i h'
    obtain ⟨k,hk,h₀⟩ := intermediate_value_Icc htu hs (show 0 ∈ Icc _ _ from ⟨h,le_of_not_ge h'⟩)
    exact rise_two hr hk (ha _ ht _ hk hk.1) (hb _ hk _ hu hk.2) (hc _ hk h₀).1
  rw [ite_eq_right h]
  split
  · rename_i h'
    obtain ⟨k,hk,h₀⟩ := intermediate_value_Icc' htu hs (show 0 ∈ Icc _ _ from ⟨h',le_of_not_ge h⟩)
    exact rise_two hr hk (hb _ ht _ hk hk.1) (ha _ hk _ hu hk.2) (hc _ hk h₀).2
  exact rise_one hr htu (hb _ ht _ hu htu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
