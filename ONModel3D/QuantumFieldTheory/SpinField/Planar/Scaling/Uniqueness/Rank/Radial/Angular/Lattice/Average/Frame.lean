module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame

/-! # The scalar and discrete parts of an angular probe

Only the compact punctured range of the track is needed to
bound the multiplier, even on a noncompact parameter space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT

variable {X : Type} [TopologicalSpace X] {α : ℝ} (T : Track α X) (ξ : Probe)

theorem Track.multiplier_continuous :
    Continuous (fun x => ξ.multiplier (T.z x)) := by
  obtain ⟨_, _, hS, hz⟩ := T.range
  refine continuous_finsetProd _ fun i _ => continuous_iff_continuousAt.mpr fun x => ?_
  exact (ξ.continuous _ (hS _ (hz x i)).1).comp (f := fun x => T.z x i)
    ((continuous_apply i).comp T.continuous).continuousAt

theorem Track.multiplier_bounded :
    ∃ C : ℝ, ∀ x, |ξ.multiplier (T.z x)| ≤ C := by
  obtain ⟨S, hc, hS, hz⟩ := T.range
  have hu : ContinuousOn ξ.unit S := fun p hp => (ξ.continuous _ (hS _ hp).1).continuousWithinAt
  obtain ⟨D, hd⟩ := hc.exists_bound_of_continuousOn hu
  refine ⟨∏ _ : Fin T.n, D, fun x => ?_⟩
  rw [Probe.multiplier, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
    (Real.norm_eq_abs _).symm.le.trans (hd _ (hz x i))

theorem Track.sites [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun x => ξ.site ∘ T.z x) :=
  Measurable.of_eval fun i => ξ.measurable.comp
    ((continuous_apply i).comp T.continuous).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
