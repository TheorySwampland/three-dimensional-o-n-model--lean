module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Shadow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The upper half of the second frame remains spacelike to
the lower hemisphere. Its lower half projects onto the first plane
inside that hemisphere together with one narrow opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

namespace Scale

variable (d : Scale c a r u h)
include d

theorem outside (hz : z ∈ box c (a+100*r) 0 (100*r)) :
    second u h (plane z) ∈ develop (above 0) := by
  have hx := d.inside (hz.1.trans (by linarith only [d.margin.1]))
  intro y hy
  apply shadow_above hy
  · rw [second_eq]; exact div_pos hz.2.1 d.tilt.1
  rw [second_eq]
  simp only [plane,d.slack]
  linarith only [mul_pos d.lip hz.2.1,mul_pos d.pos (one_pos.trans_le hx.1)]

theorem reverse (hz : z ∈ below 0) : first u (plane z) ∈ develop (below 0) := by
  intro y hy
  exact shadow_below hy (by rw [first_eq]; exact mul_neg_of_pos_of_neg d.tilt.1 hz)
    (by rw [first_eq]; exact div_neg_of_neg_of_pos hz d.tilt.1)

theorem reverse_upper (hz : z ∈ above 0) : first u (plane z) ∈ develop (above 0) := by
  intro y hy
  exact shadow_above hy (by rw [first_eq]; exact mul_pos d.tilt.1 hz)
    (by rw [first_eq]; exact div_pos hz d.tilt.1)

theorem rear_bound (hz : z ∈ box c (a+100*r) (-(100*r)) 0) :
    (change u h (plane z)).2.2 ≤ 6*u*h := by
  have hx := d.inside (hz.1.trans (by linarith only [d.margin.1]))
  rw [change_eq]
  simp only [plane,d.slack]
  rw [mul_comm 6 u,mul_assoc u 6 h]
  refine mul_le_mul_of_nonneg_left ?_ d.tilt.1.le
  linarith only [mul_neg_of_pos_of_neg d.lip hz.2.2,mul_le_mul_of_nonneg_left hx.2 d.pos.le]

theorem rear_drift (hz : z ∈ box c (a+100*r) (-(100*r)) 0) :
    |(change u h (plane z)).2.1-z.re| < r := by
  rw [change_eq]
  simp only [plane,d.drift,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos d.margin.1]
  apply mul_lt_of_lt_one_right d.margin.1
  exact abs_lt.mpr ⟨by linarith only [hz.2.1,d.margin.2],by linarith only [hz.2.2]⟩

theorem half_gap (hz : z ∈ box c (a+100*r) (-(100*r)) 0)
    (hy : y ∈ shadow (change u h (plane z))) (hp : 0 ≤ y.im) :
    y.im ≤ 6*u*h ∧ |y.re-(change u h (plane z)).2.1| < 100*r := by
  let p := change u h (plane z)
  have hq : p.1 < 0 := by
    unfold p
    rw [change_eq]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hz.2.2 d.tilt.1) d.tilt.1
  have hh : y.im ≤ p.2.2 := ((between hy).resolve_right
    (fun h => hq.not_ge (hp.trans h.2))).2
  have hv : p.2.2 ≤ 6*u*h := d.rear_bound hz
  have ht := hh.trans hv
  refine ⟨ht,?_⟩
  have hf : (y.im-p.1)*(p.2.2-y.im) ≤ (6*u*h-p.1)*(6*u*h) :=
    mul_le_mul (sub_le_sub ht le_rfl) (by linarith only [hv,hp]) (sub_nonneg.mpr hh)
      (sub_nonneg.mpr (hq.le.trans (hp.trans ht)))
  have he : p.1*(u*h) = z.im*r := by
    unfold p
    rw [change_eq,d.relation]
    simp only [plane]
    have ht' := d.tilt.1
    field_simp
  have hl : u*h ≤ r := by linarith only [d.cost,d.margin.1]
  have h₀ := pow_le_pow_left₀ (mul_nonneg d.tilt.1.le d.pos.le) hl 2
  have hg := mul_le_mul_of_nonneg_right hz.2.1.le d.margin.1.le
  change |y.re-p.2.1| < 100*r
  rw [← sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) d.margin.1.le),sq_abs]
  have hb : (p.1-y.im)*(p.2.2-y.im)+(p.2.1-y.re)^2 ≤ 0 := shadow_ineq hy
  linarith only [hf,he,h₀,hg,hb,sq_pos_of_pos d.margin.1]

theorem link (hz : z ∈ box c (a+100*r) (-(100*r)) 0) :
    change u h (plane z) ∈ develop (below 0 ∪ edge c (a+3000*r) (16*u*h)) := by
  intro y hy
  rcases lt_or_ge y.im 0 with hneg|hp
  · exact .inl hneg
  obtain ⟨ht,hw⟩ := d.half_gap hz hy hp
  refine .inr ⟨?_,by linarith only [ht,mul_pos d.tilt.1 d.pos]⟩
  linarith only [abs_sub_le y.re z.re c,abs_sub_le y.re (change u h (plane z)).2.1 z.re,
    d.rear_drift hz,hw,hz.1,d.margin.1]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
