module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Short.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Reach
import Mathlib.Tactic.Linarith

/-! # A short addition to a broad strip from the nine-cell estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short

open Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (charge)
open Reach

variable {S : Finset Sweep.Site → ℝ} {b w l m h K : ℝ}

private theorem chain (hs : StripEntropy S b) (he : ExteriorMonotone S) (h9 : Nine S 2 K)
    (hm : 0 < m) (hh : 0 < h) (hmh : m ≤ 2*h) (hhm : h ≤ m) (hl : m ≤ l)
    (T : ℝ) (k : ℕ) (hw : w = (k:ℝ)*h) :
    charge S (block w 0 m) (block w (-l) 0) (block w (-l-T) (-l)) ≤ (k:ℝ)*K := by
  let a (i : ℕ) := -(w/2)+(i:ℝ)*h
  have hu : row m (-(w/2)) (a k) = block w 0 m := by
    rw [show a k = w/2 by unfold a; linarith]
    ext z
    simp only [row,block,mem_ofPred_eq,abs_lt]
  rw [← hu]
  suffices ∀ j : ℕ, j ≤ k → charge S (row m (-(w/2)) (a j))
      (block w (-l) 0) (block w (-l-T) (-l)) ≤ (j:ℝ)*K from this k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have h₀ : row m (-(w/2)) (a 0) = ∅ := by
      ext z
      simp only [row,a,mem_ofPred_eq,Nat.cast_zero,zero_mul,add_zero,notMem_empty,iff_false]
      grind
    have hw₀ := window_row m (-(w/2)) (a 0)
    rw [h₀] at hw₀
    rw [h₀,Arm.Slot.charge_eq S hw₀ (window_block ..) (window_block ..)]
    simp only [empty_union,Nat.cast_zero,zero_mul]
    exact le_of_eq (by ring)
  | succ j ih =>
    intro hj
    have hstep : a (j+1) = a j+h := by unfold a; push_cast; ring
    have ha : -(w/2) = a j+h/2-h/2 ∨ -(w/2) ≤ a j+h/2-3*h/2 := by
      by_cases hj' : j = 0
      · subst j
        left
        simp [a]
      right
      have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj'
      unfold a
      linarith only [mul_le_mul_of_nonneg_right hj₁ hh.le]
    have hb : w/2 = a j+h/2+h/2 ∨ a j+h/2+3*h/2 ≤ w/2 := by
      rcases hj.eq_or_lt with rfl|hj'
      · left
        unfold a
        push_cast at hw
        linarith
      right
      have hj₂ : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
      unfold a
      linarith only [hw,mul_le_mul_of_nonneg_right hj₂ hh.le]
    have hprice := piece hs he h9 hm hh hmh hhm hl ha hb T
    rw [show a j+h/2+h/2 = a (j+1) by linarith,add_sub_cancel_right] at hprice
    have hinc : row m (-(w/2)) (a j) ∪
        (row m (-(w/2)) (a (j+1)) \ row m (-(w/2)) (a j)) =
        row m (-(w/2)) (a (j+1)) := by
      ext z
      simp only [row,mem_ofPred_eq,mem_union,mem_sdiff]
      grind
    rw [← hinc,Arm.Slot.chain_left S (window_row ..)
      ((window_row ..).sdiff (window_row ..)) (window_block ..) (window_block ..)]
    exact (add_le_add (ih (by omega)) hprice).trans_eq (by push_cast; ring)

theorem bound (hs : StripEntropy S b) (he : ExteriorMonotone S) (hK : 0 ≤ K)
    (h9 : Nine S 2 K) (hm : 0 < m) (hw : m ≤ w) (hl : m ≤ l) :
    stripCost S w (l+m) - stripCost S w l - m*stripRate S w ∈ Icc 0 (2*K*w/m) := by
  have hw₀ := hm.trans_le hw
  let k := ⌈w/m⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hk₁ : w ≤ k*m := (div_le_iff₀ hm).mp (Nat.le_ceil _)
  have hk₂ : (k:ℝ)*m ≤ 2*w := by
    have hu : (k:ℝ) < w/m+1 := Nat.ceil_lt_add_one (by positivity)
    have hv : (k:ℝ)-1 < w/m := by linarith
    linarith only [(lt_div_iff₀ hm).mp hv,hw]
  let h := w/(k:ℝ)
  have hh : 0 < h := div_pos hw₀ hk₀
  have hh' : w = k*h := (mul_div_cancel₀ w hk₀.ne').symm
  have h₁ : m ≤ 2*h := by
    apply le_of_mul_le_mul_left _ hk₀
    linarith
  have h₂ : h ≤ m := (div_le_iff₀ hk₀).mpr (by linarith)
  refine Reach.bound hs hw₀ (hm.trans_le hl) hm fun T _ =>
    (chain hs he h9 hm hh h₁ h₂ hl T k hh').trans ((le_div_iff₀ hm).mpr ?_)
  rw [mul_right_comm,mul_right_comm (2:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right hk₂ hK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short
end
