module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Coordinate
import Mathlib.Tactic.Linarith

/-! The nearest center on a running circular track is the endpoint
or the projection on a radial line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {d r u x y : ℝ}

def track (d r u x y : ℝ) : Prop :=
  ∃ v ∈ Icc 0 u, (x-d*sin v)^2 + (y-d*cos v)^2 < r^2

theorem before (hd : 0 < d) (hu : u ∈ Icc 0 (π/2)) (hx : x ≤ 0) (hy : 0 < y) :
    track d r u x y ↔ x^2 + (y-d)^2 < r^2 := by
  constructor
  · rintro ⟨v,hv,h⟩
    have hs := sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans (hu.2.trans (half_le_self pi_pos.le)))
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hx (mul_nonneg hd.le hs)
    have h₂ := mul_le_mul_of_nonneg_left (cos_le_one v) (mul_pos hd hy).le
    linarith only [h₁,h₂,h,congrArg (fun z => d^2*z) (sin_sq_add_cos_sq v)]
  intro h
  exact ⟨0,⟨le_rfl,hu.1⟩,by simpa using h⟩

private theorem project (x y v : ℝ) :
    (x*sin v+y*cos v)^2 + (x*cos v-y*sin v)^2 = x^2+y^2 := by
  linarith only [congrArg (fun z => (x^2+y^2)*z) (sin_sq_add_cos_sq v)]

theorem closest (hd : 0 < d) (hr : 0 < r) (hd' : r ≤ d)
    (hu : x/y ≤ u) (hx : 0 < x) (hy : 0 < y) :
    track d r u x y ↔ (d-r)^2 < x^2+y^2 ∧ x^2+y^2 < (d+r)^2 := by
  let a := arctan (x/y)
  let q := x*sin a+y*cos a
  have ha : 0 < a := arctan_pos.mpr (div_pos hx hy)
  have hh : a ≤ u := (arctan_le_self (div_pos hx hy).le).trans hu
  have h₀ : x*cos a-y*sin a = 0 := by
    have he : tan a*y = x := by rw [show tan a = x/y from tan_arctan _,div_mul_cancel₀ _ hy.ne']
    have hc : tan a * cos a = sin a := tan_mul_cos (cos_arctan_pos (x/y)).ne'
    linarith only [congrArg (fun t => t*cos a) he,congrArg (fun t => y*t) hc]
  have hq : 0 < q := add_pos (mul_pos hx (sin_pos_of_pos_of_lt_pi ha
    ((arctan_lt_pi_div_two _).trans (half_lt_self pi_pos)))) (mul_pos hy (cos_arctan_pos _))
  have he : q^2 = x^2+y^2 := by
    have h := project x y a
    rwa [h₀,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
  rw [← he,sq_lt_sq₀ (sub_nonneg.mpr hd') hq.le,sq_lt_sq₀ hq.le (add_pos hd hr).le]
  constructor
  · rintro ⟨v,_,hv⟩
    have hh' : x*sin v+y*cos v ≤ q := by
      apply (le_abs_self _).trans
      rw [← sq_le_sq₀ (abs_nonneg _) hq.le,sq_abs,he,← project x y v]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hm : (q-d)^2 < r^2 := by
      linarith only [hv,he,mul_le_mul_of_nonneg_left hh' hd.le,
        congrArg (fun z => d^2*z) (sin_sq_add_cos_sq v)]
    have hm' := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hr.le).mp
      (by rw [sq_abs]; exact hm) : |q-d| < r)
    constructor <;> linarith only [hm'.1,hm'.2]
  rintro ⟨h₁,h₂⟩
  refine ⟨a,⟨ha.le,hh⟩,?_⟩
  have ht : |q-d| < r := abs_lt.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hv := (sq_lt_sq₀ (abs_nonneg _) hr.le).mpr ht
  rw [sq_abs] at hv
  unfold q at he hv
  linarith only [hv,he,congrArg (fun z => d^2*z) (sin_sq_add_cos_sq a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
