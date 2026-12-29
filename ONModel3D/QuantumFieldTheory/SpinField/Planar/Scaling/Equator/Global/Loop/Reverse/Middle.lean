module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Slant
import Mathlib.Tactic.Linarith

/-! # The additional horizontal sweep at an oblique edge

Every point in the unmatched rows lies on a translate of the pivot
by part of each of the two new segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

namespace Slant

variable {A B : Set ℂ} {a : Circle} {x z : ℂ} {h r : ℝ}
variable (p : Slant A B a x h r)

include p

theorem middle (hz : z ∈ front B h) (hl : x.im + (h • (a:ℂ)).im ≤ z.im)
    (hu : z.im ≤ x.im) :
    ∃ s ∈ Icc (0:ℝ) h, ∃ u ∈ Icc (0:ℝ) h, z = x + s • (a:ℂ) + (u:ℂ) := by
  let s := (z.im - x.im)/(a:ℂ).im
  have hs : s ∈ Icc (0:ℝ) h := by
    refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hu) p.down.le,
      (div_le_iff_of_neg p.down).mpr ?_⟩
    rw [tangent_im] at hl
    linarith only [hl]
  let u := z.re - (x + s • (a:ℂ)).re
  have he : z = x + s • (a:ℂ) + (u:ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re,Complex.ofReal_re]
      exact (add_sub_cancel _ _).symm
    rw [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_im,tangent_im]
    unfold s
    rw [div_mul_cancel₀ _ p.down.ne,add_sub_cancel]
  obtain ⟨⟨v,hv,hv'⟩,ho⟩ := hz
  refine ⟨s,hs,u,⟨?_,?_⟩,he⟩
  · by_contra! hneg
    obtain ⟨d,hd,hd'⟩ := exists_between (lt_min p.radius (neg_pos.mpr hneg))
    have hd₀ := (lt_min_iff.mp hd').1
    have hd₁ := (lt_min_iff.mp hd').2
    have hw : z - ((d+u:ℝ):ℂ) ∈ B := by
      rw [he,Complex.ofReal_add,show x + s • (a:ℂ) + (u:ℂ) - (d + u) =
        x - d + s • (a:ℂ) by ring]
      exact p.move hs (p.inner hd hd₀)
    have hh : z-((0:ℝ):ℂ) ∈ B :=
      (section_convex p.target z).ordConnected.out hw hv' ⟨by linarith only [hd₁],hv.1⟩
    exact ho (by simpa using hh)
  have hp := p.upper hv'
  rw [he,normal_sub,normal_add,normal_add,normal_tangent,normal_real,normal_real] at hp
  refine le_trans ?_ hv.2
  apply le_of_mul_le_mul_left _ (neg_pos.mpr p.down)
  linarith only [hp]

theorem middle_ball (hz : z ∈ front B h) (hl : x.im + (h • (a:ℂ)).im ≤ z.im)
    (hu : z.im ≤ x.im) : z ∈ ball x (3*h) := by
  obtain ⟨s,hs,u,hu',rfl⟩ := p.middle hz hl hu
  rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_nonneg hs.1,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu'.1]
  linarith only [hs.2,hu'.2,p.width]

end Slant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
