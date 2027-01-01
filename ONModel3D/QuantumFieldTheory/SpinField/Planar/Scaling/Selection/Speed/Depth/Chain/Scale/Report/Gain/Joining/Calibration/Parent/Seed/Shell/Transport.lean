module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell.Average

/-! Compare weighted tests on two shells or carry an averaged measure through the corresponding measurable relabelling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell

open Finset Network Acceleration
open Recovery.Letter.Restart.Symmetry (Space site site_add site_box)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {X Y : Finset Site} {x y : Site}

variable {B C : Type} [MeasurableSpace B] [MeasurableSpace C]

theorem compare {p : Site → Site} (hi : Function.Injective p)
    (hs : (shell X).image p = shell Y)
    (μ : N (Site × B)) (ν : N (Site × C))
    (f : Table.Map (Site × B)) (g : Table.Map (Site × C)) (a b : ℝ)
    (h : ∀ z ∈ shell X, a * N.eval _ μ (atSite z f) =
      b * N.eval _ ν (atSite (p z) g)) :
    a * N.eval _ (average X μ) f = b * N.eval _ (average Y ν) g := by
  rw [evaluate,evaluate,← hs,card_image_of_injective _ hi,sum_image hi.injOn,
    mul_left_comm a,mul_left_comm b]
  refine congrArg (((shell X).card : ℝ)⁻¹ * ·) ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl h

theorem transfer {p : Site → Site} (hi : Function.Injective p)
    (hs : (shell X).image p = shell Y)
    (μ : N (Site × B)) (v : Site × B → Site × C) (hv : Measurable v)
    (h : ∀ z ∈ shell X, ∀ x, v (relocate z x) = relocate (p z) (v x)) :
    N.reindex v hv (average X μ) = average Y (N.reindex v hv μ) := by
  refine N.ext fun f => ?_
  rw [N.eval_reindex]
  have he : ∀ z ∈ shell X, 1 * N.eval _ μ (atSite z (N.pre v hv f)) =
      1 * N.eval _ (N.reindex v hv μ) (atSite (p z) f) := by
    intro z hz
    rw [N.eval_reindex]
    refine congrArg (1 * ·) (congrArg (N.eval _ μ) (Table.ext fun x => ?_))
    simp only [atSite,N.pre_apply,h z hz]
  simpa only [one_mul] using Shell.compare hi hs μ _ _ _ 1 1 he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell
end
