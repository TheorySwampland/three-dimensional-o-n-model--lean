module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Half
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The fixed-frame estimate holds almost everywhere in the joint
rotation and translation law. Integrate the sweep score directly
before converting the probe area into the half-disk bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Half
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

variable {K : ℝ}

theorem half_estimate (hs : StripEntropy S M) (he : ExteriorDecay S) {L : ℝ} (hl : 0 < L)
    (hu : ∀ᵐ ω ∂Sweep.law, sampleGain S L ω ≤ K) :
    L ^ 2 / 64 * TwoSided.pressure S (Step.halfDisk (20 * L)) 0 ≤ K := by
  have hi := integrable_scoreSum (measurable_reading S L) (reading_bound hs.site L) (window_probe L)
  apply (average_lower hs.submod hs.site he hl).trans
  exact (integral_mono_ae hi (integrable_const K) (hu.mono fun ω hw =>
    (Half.sweep hs.submod hs.translate hs.site he L ω).trans hw)).trans_eq (by simp)

theorem half_bound (h : Tube.Box S U R) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d) :
    ∃ D, 0 ≤ D ∧ Step.HalfBound S D := by
  obtain ⟨F,hf⟩ := Panel.exists_meshAt 32
  have hm := (abs_nonneg _).trans (hs.site 0 ∅)
  let K := 2 * Tip.price F M C 32 d
  have hk : 0 ≤ K := mul_nonneg zero_le_two (Tip.price_nonneg F hm hc 32 d)
  refine ⟨4 * M + 102400 * K,by positivity,?_⟩
  intro x hx
  have hp : 1 ≤ 1 + log (2 + x) := le_add_of_nonneg_right (log_nonneg (by linarith))
  have hq : 0 < (1 + x) ^ 2 := by positivity
  rw [le_div_iff₀ hq]
  rcases le_total x 1 with h₁ | h₁
  · have hu := (le_abs_self _).trans (TwoSided.pressure_bound hs.site (Step.halfDisk x) 0)
    have hv : (1 + x) ^ 2 ≤ 4 := by nlinarith
    apply (mul_le_mul_of_nonneg_right hu hq.le).trans
    exact (mul_le_mul_of_nonneg_left hv hm).trans
      ((show M * 4 ≤ 4 * M + 102400 * K by linarith only [hk]).trans
        (le_mul_of_one_le_right (by positivity) hp))
  have hl : 0 < x / 20 := by positivity
  have hf' : ∀ᵐ ω ∂Sweep.law, sampleGain S (x/20) ω ≤ K * (1 + log (2 + x/20)) :=
    hw.mono fun _ hb => Tip.frame h hs.site hb hc (by norm_num) hl hf (half_frame hl)
  have ha := half_estimate hs he hl hf'
  rw [show 20 * (x / 20) = x by ring] at ha
  have hu : TwoSided.pressure S (Step.halfDisk x) 0 * x ^ 2 ≤
      25600 * K * (1 + log (2 + x)) := by
    have hv := log_le_log (by positivity : 0 < 2 + x / 20)
      (show 2 + x / 20 ≤ 2 + x by linarith)
    linarith only [ha,mul_le_mul_of_nonneg_left hv hk]
  have hv : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have hw' : 0 ≤ 1 + log (2 + x) := zero_le_one.trans hp
  rcases le_total (TwoSided.pressure S (Step.halfDisk x) 0) 0 with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr hq.le).trans (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left hv hr,hu,mul_nonneg hm hw']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
