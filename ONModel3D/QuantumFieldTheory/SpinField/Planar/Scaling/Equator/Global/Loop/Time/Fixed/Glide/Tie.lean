module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Ceiling
public import UniqueCFT.Entropy.Loop.Fillet.Arrival
import UniqueCFT.Entropy.Loop.Fillet.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A boundary point misses the other sampled sites almost surely.
For the moving junction we test both circles, the horizontal extension
on the left and the fixed oblique ray on the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real MeasureTheory Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder (drop rise)
open Shoulder.Fillet

variable {r X L a t c d : ℝ} {z : ℂ}

private theorem arc_position (hr : 0 < r) (h₁ : c ≤ z.re) (h₂ : z.re-c ≤ r)
    (hz : z.im = d - fall r c z.re) :
    dist z (Complex.mk c (d-r)) = r := by
  have hx := pow_le_pow_left₀ (sub_nonneg.mpr h₁) h₂ 2
  rw [fall,max_eq_right (sub_nonneg.mpr h₁),drop] at hz
  rw [← sq_eq_sq₀ dist_nonneg hr.le,dist_eq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  dsimp only
  rw [hz,show d - (r - √(r^2-(z.re-c)^2)) - (d-r) = √(r^2-(z.re-c)^2) by ring,
    ← sq,← sq,sq_sqrt (sub_nonneg.mpr hx)]
  ring

private theorem miss_fall (hr : 0 < r) (he : z ≠ Complex.mk c (d-r)) :
    ∀ᵐ v ∂orientation, ∀ i : Site, i ≠ 0 →
      let w := z + rotation v (embed i)
      w.re - c ≤ r → w.im ≠ d - fall r c w.re := by
  filter_upwards [ae_avoid_line z 0 1 d (.inr one_ne_zero),ae_avoid_circle (r := r) he]
    with v hv hv' i hi
  dsimp only
  intro hx h
  by_cases hu : (z + rotation v (embed i)).re ≤ c
  · rw [fall_left hr hu,sub_zero] at h
    exact hv i hi (by rw [zero_mul,zero_add,one_mul,h])
  exact hv' i hi (arc_position hr (le_of_not_ge hu) hx h)

private theorem fixed_miss (hX : 0 < X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (hz : 0 ≤ z.im ∨ 0 ≤ z.re) :
    ∀ᵐ v ∂orientation, ∀ i : Site, i ≠ 0 →
      (z + rotation v (embed i)).im ≠ corner X L (z + rotation v (embed i)).re := by
  have he : z ≠ Complex.mk (-(X*sin L)) (rise X L-X) := by
    rintro rfl
    have hc := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower (Ioc_subset_Icc_self hL))
    dsimp only [rise] at hz
    rcases hz with hz|hz
    · linarith only [hz,mul_pos hX hc]
    exact (neg_neg_of_pos (mul_pos hX (axis_angle_sin hL))).not_ge hz
  filter_upwards [miss_fall hX he,ae_avoid_line z (tan L) 1 0 (.inr one_ne_zero)]
    with v hv hw i hi
  rw [corner]
  split
  · rename_i hx
    exact hv i hi (by linarith only [hx,mul_le_of_le_one_right hX.le (sin_le_one L)])
  intro h
  exact hw i hi (by rw [one_mul,h]; ring)

theorem corner_untied (hs : 0 < X) (hL : L ∈ Ioc (0:ℝ) (1/2)) :
    UntiedEdge (corner X L) := by
  intro z hz
  refine fixed_miss hs hL ?_
  rcases le_total z.re 0 with hx|hx
  · exact .inl ((corner_nonneg hs hL hx).trans_eq hz.symm)
  exact .inr hx

theorem track_untied (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) : UntiedEdge (track r X L t) := by
  intro z hz
  have hp := hr.trans_le hX
  let a := L-t
  let c := jointX X L a - r*sin a
  let d := jointY X L a + rise r a
  have he : z ≠ Complex.mk c (d-r) := by
    rintro rfl
    dsimp only at hz
    have hc : c ≤ jointX X L a :=
      sub_le_self _ (mul_nonneg hr.le (angle_sin (turn_range hL ht)))
    rw [track,ite_eq_left hc,wing,fall_left hr (le_refl c)] at hz
    change d-r = d-0 at hz
    linarith only [hz,hr]
  have hz' : 0 ≤ z.im ∨ 0 ≤ z.re := by
    rcases le_total z.re 0 with hy|hy
    · exact .inl ((track_nonneg hr hX hL ht hy).trans_eq hz.symm)
    exact .inr hy
  filter_upwards [miss_fall hr he,fixed_miss hp hL hz'] with v hv hw i hi
  rw [track]
  split
  · rename_i hx
    refine hv i hi ?_
    unfold c a
    linarith only [hx,mul_le_of_le_one_right hr.le (sin_le_one (L-t))]
  exact hw i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
