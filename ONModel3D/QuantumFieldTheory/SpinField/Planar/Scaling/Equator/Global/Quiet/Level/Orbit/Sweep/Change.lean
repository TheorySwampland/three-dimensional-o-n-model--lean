module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Sweep.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coordinate bounds uniform in the remote cutoff. The floor
and ceiling agree outside the narrow swept portion on the positive
axis, so newly reached points fit in the prescribed frame. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep

open Real Set Metric
open Strong.Edge (coord band)

variable {z : ℂ} {t b a e : ℝ} {W B : Set ℂ}

theorem strip_bound (hz : z ∈ roof) (hn : z ∉ bottom) :
    10^15*|z.im| ≤ 2*z.re := by
  have hx := forward hz hn
  have hy : 0 ≤ z.im := le_of_not_gt hn
  rw [abs_of_nonneg hy]
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self slope).trans slope_bound) hx.le
  unfold turn at hh
  linarith only [hh,roof_iff.mp hz,hx]

theorem added (hz : z ∈ region W B b \ closure (region W B t)) :
    b < z.re ∧ z.re ≤ t ∧ 10^15*|z.im| ≤ 2*z.re := by
  have hn : z ∉ bottom := fun h => hz.2 (subset_closure ⟨hz.1.1,.inl h⟩)
  have hi := hz.1.2.resolve_left hn
  exact ⟨hi.2,le_of_not_gt fun he => hz.2 (subset_closure ⟨hz.1.1,.inr ⟨hi.1,he⟩⟩),
    strip_bound hz.1.1.1 hn⟩

theorem short_step (ht : 0 < t) (hs : t/10^12 ≤ a) (hb : t-a ≤ b) :
    region W B b \ closure (region W B t) ⊆ closedBall (t:ℂ) (6*a) := by
  intro z hz
  obtain ⟨hl,hu,hh⟩ := added hz
  rw [mem_closedBall,dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [hh,hu,hl,ht,hs,hb]

theorem last_step (ht : 0 < t) :
    region W B 0 \ closure (region W B t) ⊆ closedBall 0 (6*t) := by
  intro z hz
  obtain ⟨hl,hu,hh⟩ := added hz
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos hl]
  linarith only [hh,hu,ht]

theorem original (hw : z ∈ W) (hz : 0 ≤ z.re)
    (h : z.re ≤ t ∨ z ∉ B) : z ∈ region W B t ↔ z ∈ bottom := by
  refine ⟨fun hh => hh.2.resolve_right (fun hf => h.elim (fun hp => hp.not_gt hf.2)
    (fun hp => hp hf.1)),fun hh => ⟨⟨?_,hw⟩,.inl hh⟩⟩
  rw [← Pivot.swing_zero bottom] at hh
  exact (bottom_shallow (‖z‖+1)).right (by linarith) ⟨le_rfl,by norm_num⟩
    turn_short turn_short.1 hz hh

theorem turned (hw : z ∈ W) (h : z.re ≤ 0 ∨ (z ∈ B ∧ t < z.re)) :
    z ∈ region W B t ↔ z ∈ roof := by
  refine ⟨fun hh => hh.1.1,fun hh => ⟨⟨hh,hw⟩,?_⟩⟩
  by_cases hi : z ∈ bottom
  · exact .inl hi
  exact .inr (h.resolve_left (forward hh hi).not_ge)

theorem flat (ht : 0 ≤ t) (ha : 0 < a) (hm : t ≤ 10^12*a)
    (hi : ball (t:ℂ) (24*a) ⊆ W) (B : Set ℂ) (b : ℝ) :
    ∀ z ∈ frontier (region W B b), dist z (t:ℂ) < 18*a → |(coord (t:ℂ) 1 z).im| ≤ a := by
  intro z hz hd
  have hr : z ∈ ball (t:ℂ) (24*a) := mem_ball.mpr (by linarith only [hd,ha])
  have h₁ : z ∈ closure roof :=
    closure_mono (show region W B b ⊆ roof from fun _ h => h.1.1) hz.1
  have h₂ : z ∉ bottom ∩ roof := by
    intro h
    refine hz.2 (interior_maximal (show (bottom ∩ roof) ∩ ball (t:ℂ) (24*a) ⊆ region W B b
      from fun _ h => ⟨⟨h.1.2,hi h.2⟩,.inl h.1.1⟩)
      ((bottom_open.inter roof_open).inter isOpen_ball) ⟨h,hr⟩)
  rw [coord_imag,Complex.ofReal_im,sub_zero]
  by_cases he : z ∈ roof
  · have hb := strip_bound he fun hh => h₂ ⟨hh,he⟩
    have hh := Strong.Edge.horizontal (t:ℂ) 1 z (t:ℂ)
    rw [coord_real,coord_real,Complex.ofReal_re,sub_self,sub_zero] at hh
    linarith only [hb,hd,(abs_le.mp hh).2,hm,ha]
  have hu := (roof_thin (‖z‖+1)).edge (z := z) ⟨h₁,fun hh => he (interior_subset hh)⟩
    (by linarith only [norm_nonneg z])
  have hh := dist_triangle z (t:ℂ) 0
  rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ht] at hh
  linarith only [hu,hh,hd,hm,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Sweep
end
