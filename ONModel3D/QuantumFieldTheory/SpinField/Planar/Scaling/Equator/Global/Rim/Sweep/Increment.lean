module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Sweep.Grid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-sided differences on an arithmetic progression -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Average

open Set (Icc left_mem_Icc right_mem_Icc)
open Finset (range sum_congr)

variable {B δ u v : ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem increment (hf : MonotoneOn f (Icc u v)) (hb : f v - f u ≤ B)
    (h : ∀ i ≤ n+1, δ*i ∈ Icc (u+δ) (v+δ)) :
    ∑ i ∈ range n, (f (δ*i+δ) - f (δ*i-δ)) ≤ 2*B := by
  let F (i : ℕ) := f (δ*i-δ)
  have hm (i : ℕ) (hi : i ≤ n+1) : δ*i-δ ∈ Icc u v := by
    obtain ⟨h₁,h₂⟩ := h i hi
    exact ⟨by linarith,by linarith⟩
  have huv : u ≤ v := (hm 0 (by omega)).1.trans (hm 0 (by omega)).2
  refine le_trans (b := ∑ i ∈ range n, (F (i+2) - F i)) ?_ (ends F ?_)
  · refine (sum_congr rfl fun i _ => ?_).le
    simp only [F,Nat.cast_add,Nat.cast_ofNat]
    rw [show δ*((i:ℝ)+2)-δ = δ*i+δ by ring]
  intro i hi j hj
  exact (sub_le_sub (hf (hm i hi) (right_mem_Icc.mpr huv) (hm i hi).2)
    (hf (left_mem_Icc.mpr huv) (hm j hj) (hm j hj).1)).trans hb

theorem decreasing (hf : MonotoneOn f (Icc u v)) (hb : f v - f u ≤ B)
    (h : ∀ i ≤ n+1, δ*i ∈ Icc (-v+δ) (-u+δ)) :
    ∑ i ∈ range n, (f (-(δ*i)+δ) - f (-(δ*i)-δ)) ≤ 2*B := by
  let F (x : ℝ) := -f (-x)
  have hm : MonotoneOn F (Icc (-v) (-u)) := by
    intro x hx y hy hxy
    exact neg_le_neg (hf ⟨by linarith [hy.2],by linarith [hy.1]⟩
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (neg_le_neg hxy))
  have hm' : F (-u) - F (-v) ≤ B := by simpa only [F,neg_neg,neg_sub_neg] using hb
  refine le_trans ?_ (increment hm hm' h)
  refine (sum_congr rfl fun i _ => ?_).le
  simp only [F,neg_sub_neg,neg_add_rev,neg_sub]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Average
end
