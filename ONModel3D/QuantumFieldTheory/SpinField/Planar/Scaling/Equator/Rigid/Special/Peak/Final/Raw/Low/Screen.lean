module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Either the origin or the moving probe is near the center of
the source. Their mutual displacement remains macroscopic on
every outer annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open Raw.Radial (Region Variables speed length panel)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

theorem width_one (hp : 0 < s) (hs : s ≤ 1) : Source.Gate.width s = 1 := by
  exact min_eq_left ((one_le_inv₀ (sqrt_pos.mpr hp)).mpr
    (by simpa using sqrt_le_sqrt hs))

theorem span_eq (hp : 0 < s) (hs : s ≤ 1) : Profile.span s = (√s)⁻¹ := by
  rw [Profile.span,width_one hp hs,one_mul]

theorem separation (b : Variables L u q r) :
    r*u ≤ L ∨ r*(speed u q-u) ≤ 4*L := by
  rcases le_total (r*u) L with h|h
  · exact .inl h
  right
  have hu := b.time.1
  have hq := b.nonneg
  have hr := b.positive
  have hl := b.unit
  have he : speed u q-u = (1-u)/(1+u*q) := by
    unfold speed
    field_simp
    ring
  have hh : r^2 ≤ 4*L*(r*u)*q := by
    refine b.lower.trans ?_
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hl.le hq)]
  rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [hh,mul_nonneg (sq_nonneg r) hu,mul_pos hl hr]

theorem spacing (b : Variables L u q r) :
    min r L ≤ 2*(r*speed u q) := by
  have hu := b.time.1
  have hq := b.nonneg
  have hr := b.positive
  have hl := b.unit
  rcases le_total L (r*u) with h|h
  · refine (min_le_right ..).trans ?_
    linarith only [h,mul_le_mul_of_nonneg_left b.track hr.le,b.moving]
  have hi : u*q*L ≤ r := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [mul_le_mul_of_nonneg_left b.upper hu,mul_le_mul_of_nonneg_right h hr.le]
  rw [speed,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (min_le_right r L) (mul_nonneg hu hq)
  linarith only [hi,he,min_le_left r L,mul_le_mul_of_nonneg_left b.numerator hr.le]

theorem eligible (e : Raw.Radial.Region s u R x) (hs : s ≤ 1) (t h : ℝ) :
    let P := panel t s u R h x
    let B := Source.Gate.scale t s u x
    min ‖P.originAt‖ ‖Patch.mark P B - P.originAt‖ ≤ 5*Profile.span s := by
  intro P B
  have hw := width_one e.curve hs
  have hu := e.time.1
  have he : P.originAt = -u • x := by
    change -(u/Source.Gate.width s) • x = _
    rw [hw,div_one]
  have hv : Patch.mark P B = -(speed u (Q s x)) • x := by
    rw [show Patch.mark P B = _ from e.mark t h,hw,div_one]
  have hh := separation e.variables
  rw [length,hw,div_one] at hh
  have hl := e.variables.unit
  rw [he,hv,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_neg,abs_of_nonneg hu,neg_sub_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e.variables.track)]
  rcases hh with h₁|h₂
  · exact (min_le_left ..).trans (by linarith only [h₁,hl])
  exact (min_le_right ..).trans (by linarith only [h₂,hl])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
