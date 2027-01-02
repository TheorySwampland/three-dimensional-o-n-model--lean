module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Null

/-! The original exterior equivalence of two raw states survives a pole change. This uses the displaced exterior test in the return chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Filter Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Mixed.Terminal (Same diagonal)
open scoped Classical Topology

variable {z w : Atlas.Space} {K : Kernel 2} {δ : ℝ} {x y : Space ℝ}

theorem same_lift (hex : Spherical.Moment.Exchangeable K)
    (hk : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x}) (h : Critical.Interaction.Conformal K δ)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : x ∈ allowed ℝ z w) (hy : y ∈ allowed ℝ z w)
    (hs : Same (Grade.law K δ) x y) :
    Same (Grade.law K δ) (lift ℝ z w x) (lift ℝ z w y) := by
  intro a
  have hu := return_lift hz hw hx
  have hv := return_lift hz hw hy
  have he := agree hex hk h hw hz
  refine tendsto_nhds_unique_of_eventuallyEq (Raw.limit (δ := δ) w z hex hk _)
    (Raw.limit (δ := δ) w z hex hk _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ (0 : Point 2) := ht
  have ha : Carries w z (Slide.act w z t a) (lift ℝ w z (Slide.act w z t a)) :=
    ⟨Slide.supported w z t ht' a,rfl⟩
  rw [map_mul (Slide.act w z t),map_mul (Slide.act w z t),Slide.fixed w z t hu.1,Slide.fixed w z t hv.1]
  exact ((ha.mul hu).value he).trans ((hs _).trans ((ha.mul hv).value he).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
