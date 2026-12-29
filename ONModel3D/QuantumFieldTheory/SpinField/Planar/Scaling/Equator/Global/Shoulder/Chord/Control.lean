module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Definition
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remainder estimates in either direction. The derivative bound
is used together with the quadratic error for arbitrary chords. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord

open Set

variable {f p : ℝ → ℝ} {d K L t M x y z : ℝ}

theorem of_deriv (hK : 0 ≤ K) (hL : 0 < L)
    (hf : ∀ x ∈ Icc (-d) d, HasDerivAt f (p x) x)
    (hp : ∀ x ∈ Icc (-d) d, |p x| ≤ K)
    (hl : ∀ x ∈ Icc (-d) d, ∀ y ∈ Icc (-d) d, |p x-p y| ≤ K/L*|x-y|) :
    Control f p d K L := by
  refine ⟨hp,fun x hx y hy => ?_⟩
  let F := fun z => f z - p x * z
  have hs : uIcc x y ⊆ Icc (-d) d := uIcc_subset_Icc hx hy
  have hd (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivWithinAt F (p z-p x) (uIcc x y) z := by
    simpa only [F,mul_one] using!
      ((hf z (hs hz)).sub ((hasDerivAt_id' z).const_mul (p x))).hasDerivWithinAt (s := uIcc x y)
  have hb (z : ℝ) (hz : z ∈ uIcc x y) : ‖p z-p x‖ ≤ K/L*|y-x| :=
    (hl z (hs hz) x hx).trans (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc hz) (div_nonneg hK hL.le))
  have he := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← sq,sq_abs] at he
  rwa [show f y - f x - p x*(y-x) = F y - F x by unfold F; ring]

theorem Control.growth (h : Control f p d K L) (hK : 0 ≤ K)
    (hx : x ∈ Icc (-d) d) (hy : y ∈ Icc (-d) d) (hL : 0 < L)
    {B : ℝ} (hb : |x-y| ≤ B*L) :
    |f x-f y| ≤ (K+B*K)*|x-y| := by
  have hc := mul_le_mul_of_nonneg_left hb (div_nonneg hK hL.le)
  rw [← mul_assoc, mul_comm (K/L) B, mul_assoc B,div_mul_cancel₀ _ hL.ne'] at hc
  have ht := h.error y hy x hx
  rw [← sq_abs,sq,← mul_assoc] at ht
  have hd := ht.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  have he : |p y*(x-y)| ≤ K*|x-y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h.slope y hy) (abs_nonneg _)
  rw [add_mul,add_comm]
  have hi := abs_sub_le (f x-f y) (p y*(x-y)) 0
  simp only [sub_zero] at hi
  exact hi.trans (add_le_add hd he)

theorem Control.lipschitz (h : Control f p d K L) (hK : 0 ≤ K)
    (hx : x ∈ Icc (-d) d) (hy : y ∈ Icc (-d) d) (hL : 0 < L) (hd : d ≤ L) :
    |f x-f y| ≤ 3*K*|x-y| := by
  rw [show 3*K = K+2*K by ring]
  exact h.growth hK hx hy hL (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord
end
