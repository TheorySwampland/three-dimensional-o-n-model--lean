module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Cosine
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Symbol
import Mathlib.Tactic

/-! Each cosine coefficient is the sum of the reflected cosine and sine
quadratic forms, divided by the square of the time period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open FixedCenter.Large.Spectrum (cosine sine cosine_sub sum_difference)
open Finset

variable {N L : ℕ+} {n d : ℕ} [NeZero n] {β : ℝ}

def channel (L : ℕ+) (β : ℝ) (i : Fin N) (x y : ZMod L.val) (w : ZMod n → ℝ) : ℝ :=
  cross β (table (L := L) i w id 0) (table i w id y) x

theorem mode_eq (L : ℕ+) (β : ℝ) (i : Fin N) (x y : ZMod L.val) (h : ZMod n) :
    (n:ℝ)^2 * mode L β i x y h =
      channel L β i x y (cosine h) + channel L β i x y (sine h) := by
  let f (t : ZMod n) := site (L := L) β i (t,x,y) * cosine h t
  have hs := sum_difference f
  rw [ZMod.card] at hs
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc
    _ = (n:ℝ) * ∑ t, f t := by unfold mode amplitude f; field_simp
    _ = ∑ u, ∑ v, f (v-u) := hs.symm
    _ = _ := by
      simp only [channel,cross_table,id,sub_zero]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [show f (v-u) = site (L := L) β i (v-u,x,y) * cosine h (v-u) from rfl,
        cosine_sub]
      ring

theorem channel_abs (hβ : 0 ≤ β) (hL : Even L.val) (hd : d ≤ L.val)
    (i : Fin N) (y : ZMod L.val) (w : ZMod n → ℝ) :
    |channel L β i d y w| ≤ channel L β i d 0 w := by
  have h := cross_abs hβ hL (continuous_table (L := L) i w id 0)
    (continuous_table i w id y) hd
  rw [table_shift β i w id d y] at h
  unfold channel
  linarith only [h]

theorem mode_abs (hβ : 0 ≤ β) (hL : Even L.val) (hd : d ≤ L.val)
    (i : Fin N) (y : ZMod L.val) (h : ZMod n) :
    |mode L β i d y h| ≤ mode L β i d 0 h := by
  have hn : 0 < (n:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  rw [← mul_le_mul_iff_right₀ hn,← abs_of_pos hn,← abs_mul,abs_of_pos hn,
    mode_eq,mode_eq]
  exact (abs_add_le _ _).trans <| add_le_add
    (channel_abs hβ hL hd _ _ _) (channel_abs hβ hL hd _ _ _)

theorem mode_nonneg (hβ : 0 ≤ β) (hL : Even L.val) (hd : d ≤ L.val)
    (i : Fin N) (h : ZMod n) : 0 ≤ mode L β i d 0 h :=
  (abs_nonneg _).trans (mode_abs hβ hL hd i 0 h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
