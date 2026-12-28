module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Chart
public import UniqueCFT.Entropy.Inner.Null

/-! A level set of the entry time is supported by two circles and
a horizontal line. A point on the front differs from both circle
centers, so simultaneous arrivals there form a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner (finite_shift_line finite_shift_circle ae_distinct_pairs)

variable {L s t r : ℝ} {z w : ℂ}

def shift (t r : ℝ) := (t:ℂ) + (r:ℂ)*Complex.I

theorem level (hr : 0 < r) (ht : time L z = r) :
    z.im = -(2*r) ∨ ‖z + shift 0 r‖ = r ∨ ‖z + shift (2*L) r‖ = r := by
  have hz : z.im ≠ 0 := by
    intro he
    rw [time,he,mul_zero,neg_zero,div_zero] at ht
    exact hr.ne ht
  rw [time,div_eq_iff (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hz))] at ht
  rcases le_total (max z.re (-(2*L)-z.re)) 0 with ha|ha
  · rw [span,max_eq_left ha] at ht
    exact Or.inl (mul_left_cancel₀ hz (by linarith only [ht]))
  rw [span,max_eq_right ha] at ht
  right
  have hh (x : ℝ) (h : (z.re+x)^2 + z.im^2 = r * (-(2*z.im))) : ‖z + shift x r‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    simp only [shift,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,
      zero_add]
    linarith only [h]
  rcases le_total (-(2*L)-z.re) z.re with hb|hb
  · rw [max_eq_left hb] at ht
    exact Or.inl (hh 0 (by rwa [add_zero]))
  rw [max_eq_right hb] at ht
  exact Or.inr (hh (2*L) (by linarith only [ht]))

theorem ties (hL : 0 ≤ L) (hs : 0 < s) (hz : z ∈ face s t) (hw : w ≠ 0) :
    {a : Circle | time L (rotation a w + z) = time L z}.Finite := by
  obtain ⟨hx,_,hr,_⟩ := face_spec hL hs hz
  have hn (u : ℝ) (hu : 0 ≤ u) : z + shift u (time L z) ≠ 0 := by
    intro h
    have ha := congrArg Complex.re h
    simp only [shift,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,Complex.zero_re] at ha
    linarith only [hx,hu,ha]
  refine ((finite_shift_line hw z (-(2*time L z))).union
    ((finite_shift_circle hw (hn 0 le_rfl) (time L z)).union
      (finite_shift_circle hw (hn (2*L) (by positivity)) (time L z)))).subset ?_
  intro a ha
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  simpa only [add_assoc] using level (hs.trans hr) (show time L (rotation a w + z) = _ from ha)

theorem solo (hL : 0 ≤ L) (hs : 0 < s) (t : ℝ) :
    ∀ᵐ ω ∂Sweep.law, ∀ i ∈ sites ω (face s t), ∀ j : Sweep.Site, j ≠ i →
      time L (position ω j) ≠ time L (position ω i) := by
  let E := {p : ℂ × ℂ | time L p.2 = time L p.1}
  have he : MeasurableSet E := measurableSet_eq_fun
    ((time_measurable L).comp measurable_snd) ((time_measurable L).comp measurable_fst)
  exact ae_distinct_pairs (window_face hs t) he (fun _ hz _ hw => ties hL hs hz hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
