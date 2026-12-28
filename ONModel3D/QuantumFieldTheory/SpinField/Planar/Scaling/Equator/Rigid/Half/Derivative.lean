module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Peak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided angular derivative test using only differentiability
of the real trace at the point of contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter Set Metric UniqueCFT.Modular.Borchers
open UniqueCFT.Modular.Inclusion (base_point top_point)
open scoped Real Topology

variable {f : ℂ → ℂ} {L : ℂ} {ε r : ℝ}

private theorem upper_norm (t : ℝ) : π ≤ ‖(t : ℂ) + π * I‖ := by
  simpa using im_le_norm ((t : ℂ) + π * I)

theorem Bounded.peak_small (h : Bounded f)
    (hd : HasDerivAt (fun t : ℝ => f t) L 0) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ strip, ‖Half.peak f L r z‖ ≤ ε := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound he)
  obtain ⟨C, hc, hb⟩ := h.bound
  let d := min δ π
  have hd' : 0 < d := lt_min hδ Real.pi_pos
  let A := ((C + C) / d + ‖L‖) / d
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => r * A) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const A
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const he] with r hr hε z hz
  have hfar (w : ℂ) (hw : w ∈ strip) (hn : d ≤ ‖w‖) : ‖Half.peak f L r w‖ ≤ ε :=
    (peak_far hr hw hc hb L hd' (hn.trans (pole_norm hr hw))).trans hε.le
  apply (h.peak L hr).maximum _ (fun t => hfar _ (top_point t)
    ((min_le_right _ _).trans (upper_norm t))) hz
  intro t
  rcases lt_or_ge ‖(t : ℂ)‖ δ with hn | hn
  · apply peak_near hr (base_point t) he.le
    rw [norm_real] at hn
    simpa only [sub_zero, ofReal_zero, real_smul, norm_real] using
      hnear (show dist t 0 < δ by rwa [dist_zero_right])
  exact hfar _ (base_point t) ((min_le_left _ _).trans hn)

/-- At a maximum of the real part on the lower edge, the boundary
tangent has nonnegative imaginary part. -/
theorem Bounded.inward (h : Bounded f)
    (hl : ∀ t : ℝ, (f t).re ≤ (f 0).re) (hu : ∀ t : ℝ, (f (t + π * I)).re ≤ (f 0).re)
    (hd : HasDerivAt (fun t : ℝ => f t) L 0) : 0 ≤ L.im := by
  by_contra! hn
  let ε := -L.im / 8
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by norm_num)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr', hs⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((hid.eventually_lt_const Real.pi_pos).and (h.peak_small hd he))).exists
  have hz : (r : ℂ) * I ∈ strip := by
    change 0 ≤ _ ∧ _ ≤ π
    simpa using And.intro hr.le hr'.le
  have hh := (peak_le_iff f L hr hz).mp (hs _ hz)
  have hnorm : ‖(r : ℂ) * I + r * I‖ = 2 * r := by
    rw [← add_mul, norm_mul, norm_I, mul_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
      abs_of_pos (add_pos hr hr), two_mul]
  rw [hnorm] at hh
  have ha := h.real_maximum hl hu hz
  have ha' : -r * L.im ≤ ‖f (r * I) - f 0 - r * I * L‖ := by
    apply le_trans _ (abs_re_le_norm _)
    apply le_trans _ (neg_le_abs _)
    simp only [sub_re, mul_re, mul_I_im, ofReal_im, ofReal_re, I_re, mul_zero, zero_mul, sub_zero]
    linarith only [ha]
  have hi := (mul_le_mul_of_nonneg_left ha' hr.le).trans hh
  unfold ε at hi
  nlinarith only [hi, mul_neg_of_pos_of_neg (sq_pos_of_pos hr) hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
