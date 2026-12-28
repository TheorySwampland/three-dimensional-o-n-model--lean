module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Tilt.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Quantitative overlap of the center and the two tilted margins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

namespace Tilt

variable (g : Tilt s) (j : Side)

theorem deviation {x y : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hx' : x < 6*s*r) (hy : |y-r| < 8*s*r) :
    |32/5*s*y - g.u*x - (32/5*s*r-x)| ≤ s*r/10 := by
  have h₀ := mul_pos g.positive hr
  have he := mul_le_mul_of_nonneg_right g.small h₀.le
  have hh := mul_le_mul_of_nonneg_right g.near hx.le
  have hq := mul_le_mul_of_nonneg_right g.le_one hx.le
  have hm := mul_le_mul_of_nonneg_right g.small
    (show 0 ≤ s*r*s from mul_nonneg h₀.le g.positive.le)
  have ha := mul_lt_mul_of_pos_left (abs_lt.mp hy).1 g.positive
  have hb := mul_lt_mul_of_pos_left (abs_lt.mp hy).2 g.positive
  have hc := mul_lt_mul_of_pos_left hx' (sq_pos_of_pos g.positive)
  exact abs_le.mpr ⟨by linarith only [ha,hq,he,h₀],by linarith only [hb,hh,he,hc,hm,h₀]⟩

theorem shift (hr : 0 < r) (hz : z ∈ Leg.room r s) :
    32/5*s*r-z.re-s*r/10 ≤ along j (g.chart j z) ∧
      along j (g.chart j z) ≤ 32/5*s*r-z.re+s*r/10 := by
  rw [horizontal]
  have ht := abs_le.mp (g.deviation hr hz.1 hz.2.1 hz.2.2)
  constructor <;> linarith only [ht]

theorem location (hr : 0 < r) (hz : z ∈ Leg.room r s) :
    0 < along j (g.chart j z) ∧ along j (g.chart j z) < 7*s*r ∧
      |(g.chart j z).im-r| < 9*s*r := by
  obtain ⟨ha,hb⟩ := g.shift j hr hz
  have hp := mul_pos g.positive hr
  refine ⟨by linarith only [ha,hz.2.1,hp],by linarith only [hb,hz.1,hp],?_⟩
  rw [vertical]
  obtain ⟨hl,hu⟩ := abs_lt.mp hz.2.2
  have hj := mul_le_mul_of_nonneg_right g.small hr.le
  have hi := mul_le_mul_of_nonneg_right g.small hp.le
  have hy : 0 < z.im := by linarith only [hl,hj,hr]
  have hy' : z.im < 2*r := by linarith only [hu,hj,hr]
  refine abs_lt.mpr ⟨?_,?_⟩
  · linarith only [hl,mul_le_mul_of_nonneg_right g.near hy.le,hi,
      mul_lt_mul_of_pos_left hy' (sq_pos_of_pos g.positive),mul_pos g.positive hz.1,hp]
  linarith only [hu,mul_le_mul_of_nonneg_right g.le_one hy.le,hi,
    mul_lt_mul_of_pos_left hz.2.1 g.positive,hp]

theorem deep (hr : 0 < r) (hz : z ∈ Leg.room r s)
    (hx : z.re < 5*s*r) (hy : z.im < r-64*s^2*r) :
    (g.chart j z).im < r-32*s^2*r := by
  rw [vertical]
  have hh : 0 < z.im := by
    linarith only [(abs_lt.mp hz.2.2).1,mul_le_mul_of_nonneg_right g.small hr.le,hr]
  linarith only [hy,mul_lt_mul_of_pos_left hx g.positive,
    mul_le_mul_of_nonneg_right g.le_one hh.le]

theorem missing (hr : 0 < r) (hz : ‖g.chart j z‖ < r)
    (hx : 8/5*s*r ≤ along j (g.chart j z)) (hx' : along j (g.chart j z) ≤ 16/5*s*r)
    (hy : r - 32*s^2*r ≤ (g.chart j z).im) : z ∈ (Leg.panel r s).band := by
  have hp := mul_pos g.positive hr
  have hm := mul_le_mul_of_nonneg_right g.small hp.le
  have hw : (g.chart j z).im < r := (Complex.im_le_norm _).trans_lt hz
  have hv : 0 < (g.chart j z).im := by
    linarith only [hy,hm,mul_le_mul_of_nonneg_right g.small hr.le,hr]
  have he := abs_le.mp (g.deviation hr (x := along j (g.chart j z)) (y := (g.chart j z).im)
    (by linarith only [hx,hp]) (by linarith only [hx',hp])
    (abs_lt.mpr ⟨by linarith only [hm,hy,hp],by linarith only [hw,hp]⟩))
  rw [← inv_horizontal] at he
  refine Leg.band hr g.positive g.small (by linarith only [he,hx',hp])
    (by linarith only [he,hx,hp]) ?_
  rw [g.norm] at hz
  rw [abs_of_neg (sub_neg.mpr ((Complex.im_le_norm _).trans_lt hz))]
  have ht : 0 < along j (g.chart j z) := by linarith only [hx,hp]
  linarith only [mul_le_mul_of_nonneg_right g.near hv.le, g.inv_vertical j z,
    mul_lt_mul_of_pos_left hw (sq_pos_of_pos g.positive),
    mul_pos g.positive ht,hy,mul_pos (sq_pos_of_pos g.positive) hr]

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
