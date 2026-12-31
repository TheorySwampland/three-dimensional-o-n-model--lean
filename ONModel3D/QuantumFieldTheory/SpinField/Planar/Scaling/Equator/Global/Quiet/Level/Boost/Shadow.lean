module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inverse images of the original thin band have uniformly
small shadows on both tilted planes. Only a quadratically thin part
of the near shadow lies above the second equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}


variable {p : Point}

theorem shadow_ineq (hz : z ∈ shadow p) :
    (p.1-z.im)*(p.2.2-z.im)+(p.2.1-z.re)^2 ≤ 0 :=
  not_lt.mp (UniqueCFT.Geometry.Pulse.mem_shadow.mp hz)

theorem between (hz : z ∈ shadow p) :
    z.im ∈ Icc p.1 p.2.2 ∨ z.im ∈ Icc p.2.2 p.1 := by
  have h₀ : (p.1-z.im)*(p.2.2-z.im) ≤ 0 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (shadow_ineq hz)
  rcases mul_nonpos_iff.mp h₀ with h|h
  · exact .inr ⟨sub_nonpos.mp h.2,sub_nonneg.mp h.1⟩
  exact .inl ⟨sub_nonpos.mp h.1,sub_nonneg.mp h.2⟩

theorem shadow_dist (hz : z ∈ shadow p) (hq : |p.1| < r) (hv : |p.2.2| < r) :
    |z.re-p.2.1| < r ∧ |z.im| < r := by
  obtain ⟨h₀,h₁⟩ := abs_lt.mp hq
  obtain ⟨h₂,h₃⟩ := abs_lt.mp hv
  constructor
  · have h : (p.1-p.2.2)^2 < (2*r)^2 := by
      rw [← sq_abs,sq_lt_sq₀ (abs_nonneg _) (by linarith only [h₀,h₁])]
      exact abs_lt.mpr ⟨by linarith only [h₀,h₃],by linarith only [h₁,h₂]⟩
    rw [← sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hq.le),sq_abs]
    linarith only [h,shadow_ineq hz,sq_nonneg (p.1+p.2.2-2*z.im)]
  rcases between hz with h|h
  · exact abs_lt.mpr ⟨h₀.trans_le h.1,h.2.trans_lt h₃⟩
  exact abs_lt.mpr ⟨h₂.trans_le h.1,h.2.trans_lt h₁⟩

theorem shadow_above (hz : z ∈ shadow p) (hq : 0 < p.1) (hv : 0 < p.2.2) :
    0 < z.im := (between hz).elim (fun h => hq.trans_le h.1) (fun h => hv.trans_le h.1)

theorem shadow_below (hz : z ∈ shadow p) (hq : p.1 < 0) (hv : p.2.2 < 0) :
    z.im < 0 := (between hz).elim (fun h => h.2.trans_lt hv) (fun h => h.2.trans_lt hq)

namespace Scale

variable (d : Scale c a r u h)
include d

theorem normal (hz : |z.im| < h) : |z.im/u| < r ∧ |u*z.im| < u*h := by
  rw [abs_div,abs_mul,abs_of_pos d.tilt.1]
  exact ⟨(div_lt_iff₀' d.tilt.1).mpr (hz.trans_eq d.relation),mul_lt_mul_of_pos_left hz d.tilt.1⟩

theorem altitude (hz : |z.im| < h) (hx : z.re ∈ Icc (1:ℝ) 3) :
    (back u h (plane z)).2.2 ∈ Ioo (-(10*r)) 0 := by
  rw [back_eq]
  simp only [plane,mem_Ioo]
  have hh : h^2 < 1 := by
    have ha := d.thin.le.trans d.margin.2
    linarith only [pow_le_pow_left₀ d.pos.le ha 2]
  have hl : |h^2*z.im| < h := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.le).trans_lt hz
  rw [lt_div_iff₀ d.tilt.1,div_lt_iff₀ d.tilt.1]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hl
  exact ⟨by linarith only [h₁,h₄,mul_le_mul_of_nonneg_left hx.2 d.pos.le,d.relation,d.pos],
    by linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hx.1 d.pos.le]⟩

theorem shifted (hz : |z.im| < h) (hx : z.re ∈ Icc (1:ℝ) 3)
    (hy : y ∈ shadow (back u h (plane z))) : |y.re-z.re| < 12*r := by
  have hd := (d.altitude hz hx)
  have hq : |(back u h (plane z)).1| < 10*r := by
    rw [back_eq]
    exact (d.normal hz).2.trans (by linarith only [d.cost,d.margin.1])
  have he := (shadow_dist hy hq (abs_lt.mpr ⟨hd.1,hd.2.trans (by linarith only [d.margin.1])⟩)).1
  have ht : |h*z.im| < r := by
    rw [abs_mul,abs_of_pos d.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (d.thin.le.trans
      (d.margin.2.trans (by norm_num)))).trans_lt (hz.trans d.thin)
  rw [back_eq] at he
  simp only [plane] at he
  exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp he).1,(abs_lt.mp ht).1,d.margin.1],
    by linarith only [(abs_lt.mp he).2,(abs_lt.mp ht).2,d.margin.1]⟩

theorem near (hz : z ∈ box c a 0 h) :
    back u h (plane z) ∈ develop (box c (a+20*r) (-(100*r)) (16*u*h)) := by
  have hz' : |z.im| < h := by rw [abs_of_pos hz.2.1]; exact hz.2.2
  have hx := d.inside (hz.1.trans (by linarith only [d.margin.1]))
  intro y hy
  have hu := abs_sub_le y.re z.re c
  have ht := d.shifted hz' hx hy
  refine ⟨by linarith only [ht,hu,hz.1,d.margin.1],?_⟩
  have h₁ := d.altitude hz' hx
  have h₂ : 0 < (back u h (plane z)).1 := by rw [back_eq]; exact mul_pos d.tilt.1 hz.2.1
  have h₃ := (between hy).resolve_left fun h => (h₂.trans_le (h.1.trans h.2)).not_ge h₁.2.le
  have h₅ := h₃.1
  rw [back_eq] at h₃
  have h₄ := (abs_lt.mp (d.normal hz').2).2
  exact ⟨by linarith only [h₁.1,h₅,d.margin.1],
    h₃.2.trans_lt (by change u*z.im < 16*u*h; linarith only [h₄,mul_pos d.tilt.1 d.pos])⟩

def Remote (c a r h : ℝ) (B : Set ℂ) :=
  ∀ z ∈ B, |z.im| < h ∧ z.re ∈ Icc (1:ℝ) 3 ∧ a+20000*r < |z.re-c|

theorem distant {B : Set ℂ} (hr : Remote c a r h B) (hz : z ∈ B) :
    boost u (plane z) ∈ develop (far c (a+10000*r)) ∧
    back u h (plane z) ∈ develop (far c (a+100*r)) := by
  obtain ⟨ht,hx,hy⟩ := hr z hz
  constructor <;> intro y hy'
  · have hi := (d.normal ht).1
    have hu := (d.normal ht).2.trans (show u*h < r by linarith only [d.cost,d.margin.1])
    have hh := (shadow_dist hy' hi hu).1
    rw [abs_sub_comm] at hh
    change |z.re-y.re| < r at hh
    change a+10000*r < |y.re-c|
    linarith only [hh,hy,abs_sub_le z.re y.re c,d.margin.1]
  have hh := d.shifted ht hx hy'
  rw [abs_sub_comm] at hh
  change a+100*r < |y.re-c|
  linarith only [hh,hy,abs_sub_le z.re y.re c,d.margin.1]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
