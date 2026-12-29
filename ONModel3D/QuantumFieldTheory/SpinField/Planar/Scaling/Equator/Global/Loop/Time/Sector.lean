module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Sector
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity in the opening at fixed radii follows by taking the
primitive of the integrable endpoint reading and dividing by the opening. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

theorem mean_continuous {M U : ℝ → ℝ → ℝ → ℝ} {B b : ℝ}
    (hs : Potential.Sector M U B) (hb : b ∈ Ioo 0 B) (x y : ℝ) :
    ContinuousAt (fun u => M u x y) b := by
  have hi := intervalIntegral.continuousOn_primitive_interval' (hs.integrable x y) left_mem_uIcc
  rw [uIcc_of_le hs.positive.le] at hi
  have hc := hi.continuousAt (Icc_mem_nhds hb.1 hb.2)
  refine (hc.div continuousAt_id hb.1.ne').congr ?_
  filter_upwards [Ioo_mem_nhds hb.1 hb.2] with u hu
  change (∫ v in (0 : ℝ)..u, U v x y) / u = M u x y
  rw [← hs.mean u ⟨hu.1,hu.2.le⟩,mul_div_cancel_left₀ _ hu.1.ne']

theorem radial_mean_continuous {S : Finset Sweep.Site → ℝ} {M B b : ℝ}
    (hs : StripEntropy S M) (h : Shoulder.Balance S B) (hb : b ∈ Ioo 0 B) (x y : ℝ) :
    ContinuousAt (fun u => Radial.mean S u x y) b :=
  mean_continuous (Radial.sector hs h) hb x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
