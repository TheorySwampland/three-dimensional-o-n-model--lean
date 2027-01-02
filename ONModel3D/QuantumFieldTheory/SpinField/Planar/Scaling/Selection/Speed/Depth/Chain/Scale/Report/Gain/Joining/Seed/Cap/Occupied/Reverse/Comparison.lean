module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Avoid

/-! Take the limit of the reflected finite pair. The exceptional pole is harmless since every repeated location receives the same displacement and the two open sides remain disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Network.Flow.Mark Spherical Filter
open QFTInfra.Foundation (Point)
open Lens (View)
open scoped Classical Topology

variable {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']
    {F : Frame κ} {c : Point 2} {r : ℝ} {z : Atlas.Space}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}
    (p : Grade.Raw l b η C A Δ) (v : View F c r) {u : ι → Leg} {x : ι' → Leg}

local notation "a₀" => 𝓝[≠] (0 : Point 2)

def displace (x : ι' → Leg) (t : Point 2) := fun i => translate (x i) t

theorem projected_limit (hz : ‖z‖ = 1) (he : z 3 = 0)
    (hu : ∀ i, Outside c r (u i)) (hx : ∀ i, Outside c r (x i)) :
    Tendsto (fun t => p.L (into v z true (product u) * into v z false (product (displace x t))))
      a₀ (𝓝 (p.L (into v z true (product u) * into v z false (product x)))) := by
  simp_rw [into_product]
  refine limit_pair p
    (u := output v z true ∘ u) (x := output v z false ∘ x)
    (f := fun t => output v z false ∘ displace x t)
    (fun i => (shifted _).output v hz he (hx i) false) ?_
    (fun i j => output_separate v hz he (hu i) (hx j))
  intro i j h
  have hh := output_injective (b := false) v hz he (hx i) (hx j) h
  exact .of_forall fun t => output_eq v z false (congrArg (· + t) hh)

include v in
theorem original_limit (hu : ∀ i, Outside c r (u i)) (hx : ∀ i, Outside c r (x i)) :
    Tendsto (fun t => p.L (product u * product (opposite c r ∘ displace x t)))
      a₀ (𝓝 (p.L (product u * product (opposite c r ∘ x)))) := by
  refine limit_pair p (fun i => (shifted _).opposite v.pos ((hx i).ne v.pos)) ?_ ?_
  · intro i j h
    have hh : (x i).1 = (x j).1 := reflected_injective c v.pos h
    exact .of_forall fun t => congrArg (reflected c r) (congrArg (· + t) hh)
  intro i j h
  have he := (hx j).inside v.pos
  change (u i).1 = reflected c r (x j).1 at h
  rw [← h] at he
  exact (lt_asymm (hu i) he)

set_option maxHeartbeats 1100000 in
theorem compare (hz : ‖z‖ = 1) (he : z 3 = 0)
    (hu : ∀ i, Outside c r (u i)) (hx : ∀ i, Outside c r (x i)) :
    p.L (into v z true (product u) * into v z false (product x)) =
      p.L (product u * product (opposite c r ∘ x)) := by
  refine tendsto_nhds_unique_of_eventuallyEq (projected_limit p v hz he hu hx)
    (original_limit p v hu hx) ?_
  filter_upwards [eventually_all.mpr (fun i => (hx i).eventually),
    eventually_all.mpr (fun i => (hx i).escapes v)] with t ht hv
  exact pair p v hz (fun i => (hu i).avoid v) (fun i => (ht i).ne v.pos)
    (fun i => (ht i).avoid v) hv (fun i => reflected_leg v.pos ((ht i).ne v.pos))
    (fun i => (hu i).domain v he true) (fun i => image_domain v he (ht i) (hv i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
