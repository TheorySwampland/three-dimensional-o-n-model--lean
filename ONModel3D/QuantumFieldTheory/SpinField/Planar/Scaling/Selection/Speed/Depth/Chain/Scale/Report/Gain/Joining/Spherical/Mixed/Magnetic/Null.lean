module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Transported

/-! The equivalence tested by all exterior words survives a change
of pole. At the missing point take the displaced exterior test to
its limit, leaving both transported states fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Filter Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Mixed.Terminal (Same diagonal)
open scoped Classical Topology

variable {z w : Atlas.Space} {K : Kernel 2} {δ : ℝ} {x y : Space ℝ}

theorem return_lift (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ allowed ℝ z w) :
    Carries w z (lift ℝ z w x) x := by
  refine Submodule.span_induction (p := fun u _ => Carries w z (lift ℝ z w u) u)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v,hv,rfl⟩
    have h' : Valid z z v := fun _ => Atlas.chart_ne hz _
    have hd := Carries.placed (J := ℝ) hz hw hv h'
    rwa [diagonal] at hd
  · rw [map_zero]
    exact ⟨Submodule.zero_mem _,map_zero _⟩
  · intro u v _ _ hu hv
    rw [map_add]
    exact ⟨Submodule.add_mem _ hu.1 hv.1,by rw [map_add,hu.2,hv.2]⟩
  intro a u _ hu
  rw [map_smul]
  exact hu.smul a

theorem same_lift (h : (magneticExtension K).IsConformal (fun _ => δ))
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : x ∈ allowed ℝ z w) (hy : y ∈ allowed ℝ z w)
    (hs : Same (Grade.law K δ) x y) :
    Same (Grade.law K δ) (lift ℝ z w x) (lift ℝ z w y) := by
  intro a
  have hu := return_lift hz hw hx
  have hv := return_lift hz hw hy
  have he := agree h hw hz
  refine tendsto_nhds_unique_of_eventuallyEq (Slide.limit w z h _)
    (Slide.limit w z h _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ (0 : Point 2) := ht
  have ha : Carries w z (Slide.act w z t a) (lift ℝ w z (Slide.act w z t a)) :=
    ⟨Slide.supported w z t ht' a,rfl⟩
  rw [map_mul (Slide.act w z t),map_mul (Slide.act w z t),Slide.fixed w z t hu.1,Slide.fixed w z t hv.1]
  exact ((ha.mul hu).value he).trans ((hs _).trans ((ha.mul hv).value he).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
