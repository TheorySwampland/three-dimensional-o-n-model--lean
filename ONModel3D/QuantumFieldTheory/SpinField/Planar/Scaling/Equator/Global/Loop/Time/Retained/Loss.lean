module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Hard angular cuts. If the prescribed cut lies above the selected
one, the fraction of the whole arm already pays the full loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem loss (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ ε ∈ Ioc (0:ℝ) 1,
      ∀ v ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
      Weighted α (Probe.Straight.loss (entropy ν) ε v) t ∧
      smooth α (Probe.Straight.loss (entropy ν) ε v) t ≤
        C*(ε^(3/200:ℝ)/v)*(1+smooth α (Solo.signal (entropy ν) (Solo.q p 1)) t) := by
  obtain ⟨Q,h⟩ := rule hν ha ha'
  refine ⟨price Q,(price_pos Q).le,fun p hp ε he v hv t => ?_⟩
  have hs := Plane.strip hν
  have hy := Prefix.straight hν ha t
  have hh := Compare.hard hs ha hv.1 he.1 hy
  have hd := h.positive he
  have hf := smooth_nonneg ha (fun s => (Edge.arm_bounds hs hv.1 s).1) t
  have hl := smooth_nonneg ha (loss_nonneg hs hd.le hv.1.le) t
  refine ⟨hh.1,le_trans ?_ (payment hν ha h hp he hv t)⟩
  rcases le_total ε (cutoff Q ε) with hle|hle
  · exact (Compare.mono hs ha hv.1 he.1 hle hy).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg he.1.le hd.le) hf))
  exact hh.2.trans ((le_mul_of_one_le_left hf ((one_le_div hd).mpr hle)).trans
    (le_add_of_nonneg_left hl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
