module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box
public import UniqueCFT.Entropy.SweepDisk

/-! Use finite-volume purity to eliminate the exterior of the outer
disk. Only the inner disk, outer disk and their difference survive
the limit in each frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound

open Filter MeasureTheory StatisticalMechanics Metric
open Window.Pulse.Tube.Box (outside_eq)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open NonGaussian (betaChi)
open Plane (entropy layer record)

namespace Round

theorem exterior_le {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (r w M : ℝ) (hw : 0 < w)
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop, ∀ {P Q : Finset Sweep.Site},
      P ⊆ layer n → Q ⊆ layer n → (∀ i ∈ P, ‖position ω i‖ ≤ r) →
      (∀ i ∈ Q, r+w ≤ ‖position ω i‖) → info (record n) ∅ P Q ≤ M) :
    exteriorCost (entropy ν) (ball 0 r) (ball 0 (r+w)) ≤ M := by
  have hi := window_ball 0 r
  have ho := window_ball 0 (r+w)
  have h₁ := integrable_sites (entropy ν) hi
  have h₂ := integrable_sites (entropy ν) ho
  have h₃ := integrable_sites (entropy ν) (ho.sdiff hi)
  have h₁₂ : Integrable (fun ω => entropy ν (sites ω (ball 0 r)) +
      entropy ν (sites ω (ball 0 (r+w)))) law := h₁.add h₂
  unfold exteriorCost Sweep.average
  rw [← integral_add h₁ h₂,← integral_sub h₁₂ h₃]
  refine (integral_mono_ae (h₁₂.sub h₃) (integrable_const M) (Eventually.of_forall fun ω => ?_)).trans_eq
    (by simp)
  let P := sites ω (ball 0 r)
  let K := sites ω (ball 0 (r+w))
  have hp : P ⊆ K :=
    sites_mono ho.bounded (ball_subset_ball (le_add_of_nonneg_right hw.le)) ω
  rw [Pi.sub_apply,sites_sdiff ho.bounded hi.bounded]
  have hb := Plane.box hν
  apply le_of_tendsto (((hb.read P).add (hb.read K)).sub (hb.read (K \ P)))
  filter_upwards [h ω,hb.grow.eventually_ge_atTop K,hb.finite] with n hn hk hf
  rw [← outside_eq hf hp hk]
  refine hn (hp.trans hk) Finset.sdiff_subset ?_ ?_
  · intro i hi'
    exact (show ‖position ω i‖ < r by
      simpa only [mem_ball,dist_zero_right] using (mem_sites hi.bounded).mp hi').le
  · intro i hi'
    have he : position ω i ∉ ball 0 (r+w) :=
      fun hm => (Finset.mem_sdiff.mp hi').2 ((mem_sites ho.bounded).mpr hm)
    simpa only [mem_ball,dist_zero_right,not_lt] using he

end Round

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound
end
