module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Income
import Mathlib.Tactic.Linarith

/-! The measured secant is bounded below by zero. Consequently
its difference from the strip charge has a common lower bound at
every time and on every table. -/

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

open Probe.Straight

def gap (S : Finset Sweep.Site → ℝ) (j : ℕ) (s : ℝ) :=
  arm S (Drift.span j) s - pairLog S s

theorem gap_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (j : ℕ) (s : ℝ) :
    Weighted α (gap (entropy ν) j) s :=
  Solo.weighted_diff (Prefix.secant hν ha (Drift.span_mem j).1 s) (Solo.strip_weighted hν ha s)

theorem gap_smooth (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (j : ℕ) (s : ℝ) :
    smooth α (gap (entropy ν) j) s =
      smooth α (arm (entropy ν) (Drift.span j)) s - smooth α (pairLog (entropy ν)) s :=
  Solo.smooth_diff (Prefix.secant hν ha (Drift.span_mem j).1 s) (Solo.strip_weighted hν ha s)

theorem Calm.signed (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν) :
    Signed t γ (gap (entropy ν)) := by
  obtain ⟨D,hD,hd⟩ := Bound.pair hν
  have hs := Plane.strip hν
  have hl (j s) := Edge.arm_bounds hs (Drift.span_mem j).1 s
  refine Recovery.signed h.alpha h.gamma hD ?_ ?_ (gap_weighted hν h.alpha) ?_ ?_
  · exact fun j => (Edge.measurable_arm hs (Drift.span_mem j).1).sub
      (reading_continuous hs).measurable
  · refine fun j => ⟨_,(ceiling_continuous hs).add (reading_continuous hs),fun s => ?_⟩
    rw [gap]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (hl j s).1).le.trans (hl j s).2) (abs_of_nonneg (hd s).1).le)
  · intro j s
    rw [gap]
    linarith only [(hl j s).1,(hd s).2]
  · simp_rw [gap_smooth hν h.alpha]
    exact h.difference hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
