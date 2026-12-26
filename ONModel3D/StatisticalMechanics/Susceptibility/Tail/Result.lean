module

public import ONModel3D.StatisticalMechanics.Susceptibility.Tail.Dyadic
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Cubic
import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Width

/-! Closing the weak-field strip argument of response/gap.md for the third
moment required in response/annulus.md. The octaves suffice up to order s.
Averaging the cuts from floor(s/2) to twice that scale absorbs the rest. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail

open Filter
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)
open Annulus (width)

variable {N : ℕ+} {i j : Fin N} {β s C M : ℝ}

theorem one_le_width (hs : 1 < s) : 1 ≤ width s := by
  have h0 := zero_lt_one.trans hs
  have hl := Real.log_pos hs
  refine (one_le_div (Real.sqrt_pos.mpr hl)).mpr (Real.sqrt_le_iff.mpr ⟨h0.le, ?_⟩)
  exact (Real.log_le_sub_one_of_pos h0).trans (by nlinarith only [hs])

theorem coefficient (hβ : 0 < β) (hs : 1 < s) (hl : 5184 * β * C ≤ Real.log s)
    (hm : M ≤ C * s * (width s) ^ 2) {q : ℕ} (hq : s ≤ 3 * (q : ℝ)) :
    24 * β * M * 2 ^ 3 ≤ (q : ℝ) ^ 3 := by
  have hs0 := zero_lt_one.trans hs
  have hlog := Real.log_pos hs
  have H : 24 * β * M * 2 ^ 3 ≤ (s / 3) ^ 3 := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 24 * β)) (by norm_num : (0 : ℝ) ≤ 2 ^ 3)).trans ?_
    rw [width, div_pow, Real.sq_sqrt hlog.le]
    field_simp
    linarith only [hl]
  exact H.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hq]) _)

theorem cubic (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β)
    (hs : Annulus.Input β i j 2) (ho : Octave β i j) : Annulus.Input β i j 3 := by
  obtain ⟨C, _, hc⟩ := hs
  obtain ⟨A, hA, ha⟩ := ho
  refine ⟨2 * (64000 + 24576 * A), by positivity, ?_⟩
  filter_upwards [hc, ha, eventually_gt_atTop 6,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (5184 * β * C))]
    with s hc' ha' hs hl h hh hh' hm
  let q := ⌊s / 2⌋₊
  let T := fieldKernel β i j h
  have h1 : 1 < s := by linarith only [hs]
  have h0 := zero_lt_one.trans h1
  have hq : (q : ℝ) ≤ s / 2 := Nat.floor_le (by positivity)
  have hq' : s ≤ 3 * (q : ℝ) := by
    have hv : s / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hs, hv]
  have hq0 : 0 < q := Nat.cast_pos.mp (show (0 : ℝ) < q by linarith only [h0, hq'])
  have hR : ((4*q : ℕ) : ℝ) ≤ 8*s := by push_cast; linarith only [hq, h0]
  have hb (a : ℕ) (hl : 4 * width s ≤ (a : ℝ)) (hu : (a : ℝ) ≤ s) :
      band T a ≤ 3 * (A * s * (width s / a) ^ 4) :=
    (Kernel.radial_set_le (by omega) hij hβ hh (fun t => 8 * a ≤ t ∧ t < 16 * a)).trans
      (mul_le_mul_of_nonneg_left (ha' h hh hh' hm a hl hu) (by norm_num))
  have B := Kernel.bound hN hij hβ hh
  have hcoef := coefficient hβ h1 hl (hc' h hh hh' hm) hq'
  refine (B.inner 3 hq0 hcoef).trans ?_
  refine (mul_le_mul_of_nonneg_left (near B h0 hm hA.le (one_le_width h1) hR hb)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail
