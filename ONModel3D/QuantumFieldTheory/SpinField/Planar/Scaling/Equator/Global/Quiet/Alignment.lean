module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A single realization and a single ratio law suffice for the entire
circle comparison. First take late times at fixed aperture, then shrink
the aperture. Both terminal errors use the same fixed-band reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real MeasureTheory StatisticalMechanics
open scoped Topology
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Time Loop.Time.Recovery
open Window (aperture table ReadingLimit)
open Change (lastFraction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ × ℝ → ℝ}
    {α p z γ q T : ℝ} {t : ℕ → ℝ}

theorem plane_aligned (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t)
    (hq : ReadingLimit (table (potential (entropy ν) α p) z) t 0 q)
    (hη : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hT : 0 < T) (n : ℕ) :
    Aligned (middle (entropy ν) (Probe.distribution hη hn) T n t)
      (fun _ => Ratio.mass T n * (2*q)) := by
  have hc : lastFraction ∈ Ioc (0:ℝ) 1 := by
    rw [lastFraction]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr
      (by linarith only [Real.add_one_le_exp 16])⟩
  have hρ := Chart.label hη hn hs
  obtain ⟨D,hD,hd⟩ := Relative.terminal hν h hρ hT n hc.1
  obtain ⟨E,_,he⟩ := Change.terminal hν h hq hρ hT n hc
  refine Change.align_of_last hν hη hn hs hT.le t n (z := z) h.gamma
    ⟨max D E,hD.trans (le_max_left ..),?_⟩
  filter_upwards [hd,he] with j hj hj' w hw a ha
  filter_upwards [hj w hw a ha,hj' w hw] with i hi hi'
  exact ⟨hi.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le),
    hi'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)⟩

variable {k : ℕ → ℕ} {L : ℕ → ℝ} {C : ℝ}

theorem flat_reading (h : Ready (entropy ν) α p z L C γ)
    (hk : Tendsto k atTop atTop)
    (hl : ∀ᶠ i in atTop, L (k i) + 2 * width 2048 (k i) ≤ t i)
    (hw : Window.Flat (table (potential (entropy ν) α p) z ∘ k) (width 2048 ∘ k) t q) :
    ReadingLimit (table (potential (entropy ν) α p) z) t 0 q := by
  have h₁ := (tables h.angle h.rate.1 (D := 2048) (by norm_num) (by norm_num)).1
  exact h₁.reading (room h₁.nonneg) hk hl hw 0

theorem flat_test (hν : IsFreeBoundaryState betaChi ν)
    (h : Ready (entropy ν) α p z L C γ)
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hl : ∀ᶠ i in atTop, L (k i) + 2 * width 2048 (k i) ≤ t i)
    (hw : Window.Flat (table (potential (entropy ν) α p) z ∘ k) (width 2048 ∘ k) t q)
    (hη : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hT : 0 < T) (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      |sampled (entropy ν) (Probe.distribution hη hn) T n t j i -
        Ratio.mass T n * (2*q)| < ε := by
  have hc := h.calm hk ht hl hw
  have hx := plane_costs hν hc hη hn hs hT n
  have hρ : ∀ᵐ κ ∂(Probe.distribution hη hn).toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    (Chart.label hη hn hs).mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  exact (comparison (Plane.strip hν) hρ hx).close
    (plane_aligned hν hc (flat_reading h hk hl hw) hη hn hs hT n) ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
