module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strip rate cancels in the finite-arm deficit. Nested sampled
windows make its two entropy terms integrable against any measurable,
essentially bounded time label, including a singular distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Filter Set Real MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {x y : Ω → ℝ} {S : Finset Site → ℝ} {v b R : ℝ}

private theorem shifted {f : ℝ → ℝ} (hf : Monotone f) (hx : Measurable x)
    (hr : ∀ᵐ r ∂ρ, |x r| ≤ R) (s : ℝ) :
    Integrable (fun r => f (s + x r)) ρ := by
  have hm : Measurable (fun r => f (s + x r)) :=
    hf.measurable.comp (measurable_const.add hx)
  refine (integrable_const (|f (s - R)| + |f (s + R)|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hr] with r h
  rw [Real.norm_eq_abs]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hl := hf (show s - R ≤ s + x r by linarith only [h₁])
  have hu := hf (show s + x r ≤ s + R by linarith only [h₂])
  exact abs_le.mpr ⟨by linarith only [hl, neg_le_abs (f (s - R)), abs_nonneg (f (s + R))],
    by linarith only [hu, le_abs_self (f (s + R)), abs_nonneg (f (s - R))]⟩

/-- The entropy itself need not be monotone in the radius. Subtract
it from the single-site bound times area to get a second monotone
observable. -/
theorem nested (hb : SiteBound S b) {U : ℝ → Set ℂ}
    (hw : ∀ t, Sweep.Window (U t)) (hu : Monotone U)
    (hx : Measurable x) (hr : ∀ᵐ r ∂ρ, |x r| ≤ R) (s : ℝ) :
    Integrable (fun r => Sweep.average S (U (s + x r))) ρ := by
  have h₁ : Monotone (fun t => volume.real (U t)) :=
    fun _ t h => measureReal_mono (hu h) (hw t).bounded.measure_lt_top.ne
  have h₂ : Monotone (fun t => volume.real (U t) * b - Sweep.average S (U t)) := by
    intro t u h
    linarith only [average_sub_le_of_subset hb (hw t) (hw u) (hu h)]
  have hi := ((shifted h₁ hx hr s).mul_const b).sub (shifted h₂ hx hr s)
  simpa only [Pi.sub_def, sub_sub_cancel] using hi

def deficit (S : Finset Site → ℝ) (v t : ℝ) : ℝ :=
  (Sweep.cost S (exp t) (exp t * v) - diskCost S (exp t)) / v - exp t * stripCeiling S

theorem cancel (hs : StripEntropy S b) (hv : 0 < v) (s : ℝ) :
    arm S v s / v - reading S s = deficit S v s := by
  rw [arm_eq hs, reading, stripGap, deficit]
  field_simp
  ring

theorem integrable_deficit (hs : StripEntropy S b) (hv : 0 < v) (hx : Measurable x)
    (hr : ∀ᵐ r ∂ρ, |x r| ≤ R) (s : ℝ) :
    Integrable (fun r => deficit S v (s + x r)) ρ := by
  have ht : Monotone (fun t => tube (exp t) 0 (exp t * v)) := by
    intro t u h z hz
    have he := exp_le_exp.mpr h
    obtain ⟨p, hp, hz⟩ := (mem_tube_iff_exists (mul_pos (exp_pos t) hv).le).mp hz
    exact (mem_tube_iff_exists (mul_pos (exp_pos u) hv).le).mpr
      ⟨p, ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right he hv.le)⟩, hz.trans_le he⟩
  have hd : Monotone (fun t => Metric.ball (0 : ℂ) (exp t)) :=
    fun _ _ h => Metric.ball_subset_ball (exp_le_exp.mpr h)
  have h₁ := nested hs.site (fun _ => window_tube _ _ _) ht hx hr s
  have h₂ := nested hs.site (fun _ => window_ball _ _) hd hx hr s
  exact ((h₁.sub h₂).div_const v).sub ((shifted exp_strictMono.monotone hx hr s).mul_const
    (stripCeiling S))

def mean (S : Finset Site → ℝ) (ρ : Measure Ω) (x y : Ω → ℝ) (v s : ℝ) :=
  ∫ r, deficit S v (s + x r) + deficit S v (s + y r) ∂ρ

theorem average (hs : StripEntropy S b) (hx : Measurable x) (hy : Measurable y)
    (hr : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R) :
    Average (fun v s => arm S v s / v) (reading S) (mean S ρ x y) ρ x y := by
  filter_upwards [self_mem_nhdsWithin] with v hv
  filter_upwards with s
  simp only [cancel hs (show 0 < v from hv)]
  exact ⟨(integrable_deficit hs hv hx (hr.mono fun _ h => h.1) s).add
    (integrable_deficit hs hv hy (hr.mono fun _ h => h.2) s), rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
end
