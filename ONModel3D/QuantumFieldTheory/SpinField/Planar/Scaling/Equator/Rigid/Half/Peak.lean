module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Damping a boundary Taylor remainder by a pole below the strip
allows a boundary derivative on the real axis to control the inward
difference quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter Set UniqueCFT.Modular.Borchers
open UniqueCFT.Modular.Inclusion (base_point top_point)
open scoped Real Topology

def peak (f : ℂ → ℂ) (L : ℂ) (r : ℝ) (z : ℂ) :=
  (r : ℂ) * (f z - f 0 - z * L) / (z + r * I) ^ 2

variable {f : ℂ → ℂ} {z L : ℂ} {r C δ : ℝ}

theorem pole_lower (_hr : 0 < r) (hz : z ∈ strip) : r ≤ ‖z + r * I‖ := by
  have h := im_le_norm (z + r * I)
  simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero] at h
  exact (le_add_of_nonneg_left hz.1).trans h

theorem pole_ne (hr : 0 < r) (hz : z ∈ strip) : z + r * I ≠ 0 :=
  norm_pos_iff.mp (hr.trans_le (pole_lower hr hz))

theorem pole_norm (hr : 0 < r) (hz : z ∈ strip) : ‖z‖ ≤ ‖z + r * I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, add_re, add_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im,
    neg_zero, add_zero]
  nlinarith only [mul_nonneg hr.le hz.1, sq_nonneg r]

theorem peak_le_iff (f : ℂ → ℂ) (L : ℂ) (hr : 0 < r) (hz : z ∈ strip) :
    ‖peak f L r z‖ ≤ C ↔ r * ‖f z - f 0 - z * L‖ ≤ C * ‖z + r * I‖ ^ 2 := by
  rw [peak, norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    div_le_iff₀ (sq_pos_of_pos (hr.trans_le (pole_lower hr hz)))]

theorem peak_near (hr : 0 < r) (hz : z ∈ strip) (hc : 0 ≤ C)
    (h : ‖f z - f 0 - z * L‖ ≤ C * ‖z‖) : ‖peak f L r z‖ ≤ C := by
  rw [peak_le_iff _ _ hr hz]
  refine (mul_le_mul (pole_lower hr hz)
    (h.trans (mul_le_mul_of_nonneg_left (pole_norm hr hz) hc))
    (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  ring

theorem peak_far (hr : 0 < r) (hz : z ∈ strip) (hc : 0 < C)
    (hb : ∀ w ∈ strip, ‖f w‖ ≤ C) (L : ℂ) (hd : 0 < δ) (hδ : δ ≤ ‖z + r * I‖) :
    ‖peak f L r z‖ ≤ r * (((C + C) / δ + ‖L‖) / δ) := by
  let d := ‖z + r * I‖
  have hp : 0 < d := hd.trans_le hδ
  have h0 : (0 : ℂ) ∈ strip := by simpa using base_point 0
  have he : ‖f z - f 0 - z * L‖ ≤ C + C + d * ‖L‖ := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact add_le_add ((norm_sub_le ..).trans (add_le_add (hb _ hz) (hb _ h0)))
      (mul_le_mul_of_nonneg_right (pole_norm hr hz) (norm_nonneg _))
  refine le_trans (b := r * (((C + C) / d + ‖L‖) / d)) ?_ (by gcongr)
  rw [peak_le_iff _ _ hr hz]
  apply (mul_le_mul_of_nonneg_left he hr.le).trans_eq
  change r * (C + C + d * ‖L‖) = r * (((C + C) / d + ‖L‖) / d) * d ^ 2
  field_simp

theorem Bounded.peak (h : Bounded f) (L : ℂ) (hr : 0 < r) : Bounded (Half.peak f L r) := by
  obtain ⟨B, hb, hB⟩ := h.bound
  refine Bounded.of_bound ?_ ?_ (fun z hz => peak_far hr hz hb hB L hr (pole_lower hr hz))
  · exact ((differentiableOn_const (r : ℂ)).mul ((h.diff.sub_const _).sub
      (differentiableOn_id.mul_const _))).div ((differentiableOn_id.add_const _).pow 2)
        (fun z hz => pow_ne_zero 2 (pole_ne hr (punctured_le (interior_le hz))))
  exact (continuousOn_const.mul ((h.continuous.sub continuousOn_const).sub
    (continuousOn_id.mul continuousOn_const))).div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun z hz => pow_ne_zero 2 (pole_ne hr hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
