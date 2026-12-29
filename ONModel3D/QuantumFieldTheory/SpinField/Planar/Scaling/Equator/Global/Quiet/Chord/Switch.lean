module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Branch
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The tangent coordinate and the graph coordinate can select
different branches only below both graphs or above both graphs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p N t x : ℝ} {j : End} {z : ℂ}

private theorem low {x y x₀ y₀ c s : ℝ} (hc : 1/2 ≤ c) (hs : 0 < s) (hu : s ≤ 1)
    (h : 0 < c*(x-x₀) - s*(y-y₀)) (hx : x ≤ x₀) :
    y < y₀ - 1/32 * |x-x₀| := by
  have hneg := mul_le_mul_of_nonpos_right hc (sub_nonpos.mpr hx)
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  apply (mul_lt_mul_iff_right₀ hs).mp
  linarith only [h,hneg,hx,mul_le_mul_of_nonpos_right hu (sub_nonpos.mpr hx)]

private theorem high {x y x₀ y₀ c s : ℝ} (hc : 1/2 ≤ c) (hs : 0 < s) (hu : s ≤ 1)
    (h : c*(x-x₀) - s*(y-y₀) ≤ 0) (hx : x₀ ≤ x) :
    y₀ + 1/32 * |x-x₀| ≤ y := by
  have hpos := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx)
  rw [abs_of_nonneg (sub_nonneg.mpr hx)]
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [h,hpos,hx,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hx)]

theorem seam_value (hp : Small p) (ht : t ∈ range p j) :
    front t (meet p t) = t*(cos (angle p t)-1) := by
  have hu : 0 ≤ cos (angle p t) := by linarith only [angle_min hp ht]
  rw [front,pin,sin_zero,mul_zero,add_zero,meet,lift_angle (hp.positive ht).ne' hu,cos_zero]
  ring

theorem seam_dist (hp : Small p) (hb : p ≤ 1/100000)
    (ht : t ∈ range p j) (hx : x ∈ Icc 0 (2*p)) :
    |front t x - front t (meet p t)| ≤ 1/32 * |x-meet p t| ∧
    |back p t x - front t (meet p t)| ≤ 1/32 * |x-meet p t| := by
  have hm := Ioo_subset_Icc_self (meet_mem hp ht)
  refine ⟨pin_dist (hp.positive ht).ne' (front_valid hp hb ht hm)
    (front_valid hp hb ht hx),?_⟩
  rw [contact hp ht,back,back,sub_sub_sub_cancel_right]
  simpa only [sub_sub_sub_cancel_right] using pin_dist (back_ne hp ht)
    (back_valid hp hb ht hm) (back_valid hp hb ht hx)

theorem motion_scaled (hp : Small p) (ht : t ∈ range p j) (hN : 0 < N) (z : ℂ) :
    (motion p N t z).re = N*(cos (angle p t)*(z.re/N-meet p t) -
      sin (angle p t)*(z.im/N-front t (meet p t))) := by
  rw [motion_re,seam_value hp ht]
  field_simp

theorem local_iff (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j) (hz : z ∈ Strip.window (span p N)) :
    motion p N t z ∈ localSet (N*t) (N*other p t) ↔ z.im < roof p N t z.re := by
  have ha := deflection hp ht
  have hs : 0 < sin (angle p t) := sin_pos_of_pos_of_lt_pi
    (by linarith only [ha.1,hp.pos]) (by linarith only [ha.2,hb,pi_gt_three])
  have hd := seam_dist hp hb ht (normalized hN (Ioo_subset_Icc_self hz.1))
  rw [localSet,mem_ofPred_eq,roof,← div_lt_iff₀' hN]
  split
  · rename_i hu
    rw [first_branch hp hb hN ht hz]
    rcases le_or_gt (z.re/N) (meet p t) with h|h
    · rw [profile_front h]
    rw [profile_back hp ht h.le]
    rw [motion_scaled hp ht hN] at hu
    have hv := high (angle_min hp ht) hs (sin_le_one _)
      (le_of_not_gt fun h => hu.not_gt (mul_pos hN h)) h.le
    have h₁ := (abs_le.mp hd.1).2
    have h₂ := (abs_le.mp hd.2).2
    exact iff_of_false (by linarith only [h₁,hv]) (by linarith only [h₂,hv])
  rename_i hu
  rw [second_branch hp hb hN ht hz]
  rcases le_or_gt (meet p t) (z.re/N) with h|h
  · rw [profile_back hp ht h]
  rw [profile_front h.le]
  rw [motion_scaled hp ht hN,not_le,mul_pos_iff_of_pos_left hN] at hu
  have hv := low (angle_min hp ht) hs (sin_le_one _) hu h.le
  exact iff_of_true (by linarith only [(abs_le.mp hd.2).1,hv])
    (by linarith only [(abs_le.mp hd.1).1,hv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
