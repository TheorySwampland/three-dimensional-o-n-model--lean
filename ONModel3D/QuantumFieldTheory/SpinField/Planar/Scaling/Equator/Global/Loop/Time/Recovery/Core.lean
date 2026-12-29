module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the straight core directly with the power signal at a
nearby sampled arm length. The two signed readings are subtracted
before transferring the positive core to the raw interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)

open Probe.Straight
open Probe

theorem Calm.signal (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ D ≥ (0:ℝ), ∃ G : ℕ → ℝ → ℝ, Cost t γ G ∧ ∀ᶠ j in atTop, ∀ s : ℝ,
      smooth α (Solo.signal (entropy ν) (Solo.q p 1)) s ≤ D + G j s ∧
      smooth α (Solo.signal (entropy ν) (Solo.q p (exp (aperture z j)))) s -
        smooth α (arm (entropy ν) (Drift.span j)) s ≤ G j s := by
  obtain ⟨K,H,hK,hH,hc⟩ := h.compare hν
  obtain ⟨D,hD,hd⟩ := Solo.strip_bound hν h.alpha
  refine ⟨D,hD,_,h.allowance hν hK hH,?_⟩
  filter_upwards [hc] with j hj s
  have hu := Solo.q_weighted hν h.alpha p 0 s
  rw [exp_zero] at hu
  have hx := h.aperture_small j
  have hm := signal_mono (Plane.strip hν) h.power.1 (show exp (aperture z j) ∈ Ioc (0:ℝ) 1 from
    ⟨exp_pos _,by linarith only [hx]⟩)
  refine ⟨(Solo.smooth_mono h.alpha hu (Solo.q_weighted hν h.alpha p _ s) hm).trans ?_,(hj s).2⟩
  linarith only [(hj s).1,hd s]

variable {w L : ℝ}

theorem core_window (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < α) (hp : 0 < p) (he : exp x ≤ a)
    (hw : 0 < w) (hv : 2*w ≤ Drift.span j) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    floor α 0 L * Turn.reading (entropy ν) L a w u ≤ 2 *
      (smooth α (Solo.signal (entropy ν) (Solo.q p (exp x))) (u+s) -
        smooth α (arm (entropy ν) (Drift.span j)) (u+s) +
        smooth α (loss (entropy ν) (exp x) (2*w)) (u+s)) := by
  have h := Plane.strip hν
  have hh := core_signal h (Plane.reflection hν) hp (exp_pos x) he hw hv
  have hq := Solo.q_weighted hν ha p x (u+s)
  have hf := Prefix.secant hν ha (Drift.span_mem j).1 (u+s)
  have hl := Retained.Compare.hard h ha (mul_pos two_pos hw) (exp_pos x)
    (Prefix.straight hν ha (u+s))
  have hw' := ((Solo.weighted_diff hq hf).add hl.1).scale 2
  rw [← Solo.smooth_diff hq hf,← Solo.smooth_sum (Solo.weighted_diff hq hf) hl.1,
    ← Solo.smooth_scale]
  refine local_read ha hs (Front.core_observed h a w (Turn.window_scale u L)).integrable
    ?_ hw' (fun _ _ => hh _)
  exact fun y => (Front.core_nonneg h ((exp_pos x).le.trans he) hw.le (exp_pos y)).trans (hh y)

theorem Calm.strip (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ D ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ G : ℕ → ℝ → ℝ, Cost t γ G ∧
      ∀ᶠ j in atTop, ∀ a w : ℝ, exp (aperture z j) ≤ a →
      0 < w → 2*w ≤ Drift.span j → Drift.span j ≤ exp (1/10) * (2*w) →
      ∀ L u : ℝ, ∀ s ∈ Icc (0:ℝ) 1,
        floor α 0 L * Turn.reading (entropy ν) L a w u ≤
          2 * (G j (u+s) + K*exp (-γ*j) * (1 + D + G j (u+s))) := by
  obtain ⟨D,hD,G,hG,hg⟩ := h.signal hν
  obtain ⟨C,hC,hc⟩ := Retained.loss hν h.alpha h.slow
  refine ⟨D,hD,C*exp (1/10),by positivity,G,hG,?_⟩
  filter_upwards [hg] with j hj a w he hw hv hle L u s hs
  have hi := Drift.span_mem j
  have hx := h.aperture_small j
  have hp := mul_pos two_pos hw
  have hu := (hc p h.power _ ⟨exp_pos _,by linarith only [hx]⟩
    (2*w) ⟨hp,hv.trans hi.2⟩ (u+s)).2
  have hz := Retained.charge_nonneg hν h.alpha h.power (u+s)
  have h₁ := (hj (u+s)).1
  have h₂ : (exp (aperture z j))^(3/200:ℝ)/(2*w) ≤ exp (1/10)*exp (-γ*j) := by
    rw [div_le_iff₀ hp]
    have hy := (div_le_iff₀ hi.1).mp (h.tail j)
    exact hy.trans ((mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans_eq (by ring))
  refine (core_window hν h.alpha h.power.1 he hw hv s hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hj (u+s)).2 (hu.trans ?_)) zero_le_two)
  have hk := mul_le_mul_of_nonneg_left h₂ hC
  rw [← mul_assoc] at hk
  exact mul_le_mul hk (by linarith only [h₁]) (add_nonneg zero_le_one hz) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
