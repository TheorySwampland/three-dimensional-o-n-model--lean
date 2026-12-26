module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Envelope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dilation

/-! A dilation of a calibrated sample factors out its two-point
reading at the dilation radius. Taking the running maximum of
the weighted readings preserves this identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open NonGaussian Scaling QFTInfra.Foundation
open Harmonic.Spatial (unit unit_pos)
open Scaling.Collision.Pole (tip tip_ne_zero)
open Scaling.FirstZero.Return (Tail shift)
open Scaling.FirstZero.Orbit (list list_scale_down_on list_scale_up_on)

variable {ν : History.State} {r t : ℝ}

theorem Shape.rescale {g : ℝ → ℝ} (h : Shape g) {f : ℝ → ℝ} (hf : Shape f)
    (hr : 0 < r) (he : ∀ s : ℝ, 0 < s → g (r*s) = g r * f s) (ht : 0 < t) :
    envelope g (r*t) = g r * envelope f t := by
  have hs (s : ℝ) (hp : 0 < s) :
      (r*s)^2 * g (r*s) = r^2 * g r * (s^2 * f s) := by
    rw [he s hp, mul_pow, mul_mul_mul_comm]
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_pos hr ht).ne')
  conv_rhs => rw [mul_pow, mul_mul_mul_comm]
  apply le_antisymm
  · obtain ⟨u,hu,hu',ha⟩ := h.attain (mul_pos hr ht)
    have hv := div_pos hu hr
    have hb := hs (u/r) hv
    rw [mul_div_cancel₀ _ hr.ne'] at hb
    rw [ha, hb]
    exact mul_le_mul_of_nonneg_left (hf.point_le hv ((div_le_iff₀' hr).mpr hu'))
      (mul_nonneg (sq_nonneg _) (h.pos hr).le)
  · obtain ⟨u,hu,hu',ha⟩ := hf.attain ht
    rw [ha, ← hs u hu]
    exact h.point_le (mul_pos hr hu) (mul_le_mul_of_nonneg_left hu' hr.le)

private theorem profile_scale (A : Sample.Family ν) (U V : Tail) {c : ℝ} (hr : 0 < r)
    (he : A.E ∈ V.val)
    (hs : ∀ {P N : List (Point 2)}, (P ++ N).Nodup →
      list U ν A.z (P.map (r • ·)) (N.map (r • ·)) =
        c^(P.length + N.length) * list V ν A.z P N)
    (ht : 0 < t) : profile A U (r*t) = profile A U r * profile A V t := by
  have hc := Sample.scale_pair A.sample hr (Sample.one A.calibrate (A.sample V) he) hs
  have hx : (0 : Point 2) ≠ t • tip := (smul_ne_zero ht.ne' tip_ne_zero).symm
  have hy : (0 : Point 2) ≠ (r*t) • tip := (smul_ne_zero (mul_pos hr ht).ne' tip_ne_zero).symm
  have h := hs (show ([(0 : Point 2)] ++ [t • tip]).Nodup by simp [hx])
  simp only [List.map_cons, List.map_nil, smul_zero, smul_smul, List.length_cons, List.length_nil,
    Sample.list_pair (A.sample U) hy, Sample.list_pair (A.sample V) hx] at h
  change profile A U (r*t) = c^2 * profile A V t at h
  rw [hc] at h
  exact h

theorem profile_down (A : Sample.Family ν) (U : Tail) (m : ℕ)
    (he : A.E ∈ (shift.symm^[m] U).val) (ht : 0 < t) :
    profile A U (unit m * t) = profile A U (unit m) * profile A (shift.symm^[m] U) t := by
  obtain ⟨c,hc,hl⟩ := A.calibrate.down U m
  exact profile_scale A U _ (c := c) (unit_pos m) he
    (fun hi => list_scale_down_on (A.sample U) m hc hl hi) ht

theorem profile_up (A : Sample.Family ν) (U : Tail) (m : ℕ)
    (he : A.E ∈ (shift^[m] U).val) (ht : 0 < t) :
    profile A U ((2:ℝ)^m * t) = profile A U ((2:ℝ)^m) * profile A (shift^[m] U) t := by
  obtain ⟨c,hc,hl⟩ := A.calibrate.up U m
  exact profile_scale A U _ (c := c) (pow_pos zero_lt_two m) he
    (fun hi => list_scale_up_on (A.sample U) m hc hl hi) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
