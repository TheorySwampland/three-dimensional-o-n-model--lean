module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Mirror

/-! Connect two different coordinate directions by a corner, then
insert a third direction if the two ends face opposite ways. Each use
of the three-leg comparison costs one ordinary axial ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Decay.Growth (radius_le_iff coord_le triple triple_translate)
open Charge.Tail (radius)

variable {h g G B T : ℝ} {r : ℕ} {x y z : Site}

private theorem relay (hh : 0 < h) (hs : Shell h r g G B)
    (hx : r ≤ radius x) (hy : r ≤ radius y) (hz : radius z ≤ r)
    (hl : triple 0 1 (state h) 0 x z ≤ T) (hr : triple 0 1 (state h) 0 y z ≤ T) :
    triple 0 1 (state h) 0 x y ≤ 2 * T * (G/g) := by
  have ht := triangle hh 0 x y z
  simp only [sub_zero] at ht
  have hT := (triangle_nonneg hh _ _ _).trans hl
  have he := add_le_add (mul_le_mul hl (hs.ordinary _ hy) (Split.pair_nonneg hh _) hT)
    (mul_le_mul hr (hs.ordinary _ hx) (Split.pair_nonneg hh _) hT)
  rw [← mul_div_assoc,le_div_iff₀ hs.small]
  exact (mul_le_mul_of_nonneg_left (hs.lower _ hz) (triangle_nonneg hh _ _ _)).trans
    (ht.trans (he.trans_eq (by ring)))

private theorem corner (hh : 0 < h) (hs : Shell h r g G B)
    (i j : Fin 3) (hij : i ≠ j) (hx : r ≤ (x i).natAbs) (hy : r ≤ (y j).natAbs) :
    triple 0 1 (state h) 0 x y ≤ 2 * (2 * B * G) * (G/g) := by
  let sign (a : ℤ) := if a < 0 then -(r:ℤ) else r
  let z : Site := fun k => if k = i then sign (x i) else if k = j then sign (y j) else 0
  have hz : radius z ≤ r := by
    rw [radius_le_iff]
    intro k
    unfold z sign
    split_ifs <;> omega
  refine relay hh hs (hx.trans (coord_le _ _)) (hy.trans (coord_le _ _)) hz
    (side hh hs i ?_) (side hh hs j ?_)
  · simp only [z,ite_true,sign]
    split <;> omega
  · simp only [z,ite_eq_right (Ne.symm hij),ite_true,sign]
    split <;> omega

theorem corners (hh : 0 < h) (hs : Shell h r g G B)
    (hx : r ≤ radius (y-x)) (hy : r ≤ radius (z-x)) :
    triple 0 1 (state h) x y z ≤ 8 * B * G * (G/g)^2 := by
  rw [triple_translate (stationary hh)]
  obtain ⟨i,hi⟩ := radius_coord (y-x)
  obtain ⟨j,hj⟩ := radius_coord (z-x)
  obtain ⟨k,hik,hjk⟩ :=
    (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k) i j
  let u : Site := Pi.single k (r:ℤ)
  have hu : radius u ≤ r := by
    rw [radius_le_iff]
    intro a
    by_cases ha : a = k
    · simp [u,ha]
    simp [u,Pi.single_eq_of_ne ha]
  have hk : r ≤ (u k).natAbs := by simp [u]
  refine (relay hh hs hx hy hu
    (corner hh hs i k hik (hx.trans_eq hi.symm) hk)
    (corner hh hs j k hjk (hy.trans_eq hj.symm) hk)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
