module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Site

/-! Combine the single-cell readout with a sparse set of child
representatives. The propagation law is only needed on that set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {V E W X Z : Type*} [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K C : ℝ}

variable {Y I V' : Type*} [Fintype Y] [Fintype I]
    [NormedAddCommGroup V'] [NormedSpace ℝ V']

structure Edge (x : Site V W X Z K) (y : Site V' W Y Z K)
    (q : W →L[ℝ] E) (b : E →L[ℝ] W) (A : V →L[ℝ] V')
    (I : Type*) [Fintype I] where
  pick : Y × I ↪ X
  near : ∀ z i j, exp (x.r z (pick (i,j)) - y.r z i) ≤ 2
  L : E ≃L[ℝ] E
  inverse : ∀ v, ‖L.symm v‖ ≤ (Fintype.card I:ℝ)*K*‖v‖
  moved : Y → I → E →L[ℝ] W
  cost : ∀ i j, ‖moved i j‖ ≤ K
  close : ∀ i j, ‖1-q.comp (moved i j)‖ ≤ 1/2
  step : ∀ v : Y → I → E,
    A (x.put (place pick (fun i j => b (v i j)))) =
      y.put (fun i => ∑ j, moved i j (L (v i j)))

namespace Edge

variable {x : Site V W X Z K} {y : Site V' W Y Z K} {q : W →L[ℝ] E}
    {b : E →L[ℝ] W} {A : V →L[ℝ] V'} (e : Edge x y q b A I)

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem selected (u : Y × I ↪ X) (v : Y → I → E) :
    bundle (fun _ => b) (place u v) = place u (fun i j => b (v i j)) := by
  funext i
  change b (place u v i) = _
  by_cases hi : i ∈ Set.range u
  · obtain ⟨⟨y,j⟩,rfl⟩ := hi
    rw [place_on,place_on]
  rw [place_off _ _ hi,place_off _ _ hi,map_zero]

def row : Row (y.Q q) (A.comp (x.S b)) e.pick y.put K where
  read _ := q
  moved := e.moved
  scale := e.L
  localize a i := by
    rw [Site.Q,ContinuousLinearMap.comp_apply,y.retract]
    rfl
  sum a := by
    rw [ContinuousLinearMap.comp_apply,Site.S,ContinuousLinearMap.comp_apply,selected]
    exact e.step a
  bounded := e.cost
  close := e.close
  inverse := e.inverse

include e in
theorem back [CompleteSpace E] [Nonempty I] (hk : 1 ≤ K) :
    Nonempty (Back (y.Q q) (A.comp (x.S b)) x.r y.r y.P (4*K^2)) :=
  e.row.back hk y.price x.r y.r y.P e.near y.write

end Edge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
