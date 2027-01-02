module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Admitted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mark the deleted ball and the preimages of enlarged middle supports on each original sphere. Any protected graph avoiding this region can be used in the corresponding exterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Lens (View Away depth)
open Belt (Loose reach site)
open Observe (Admitted)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U : ℝ} {v : View F c r}
    {M : Model F} {b : Bool} {g J : Graph}

def obstacle (v : View F c r) (M : Model F) (U : ℝ) (b : Bool) (J : Graph) :=
  {x : Atlas.Space | ‖x‖ = 1 ∧
    (dist x (-v.axis) ≤ depth F U*r ∨
      ∃ i, dist (J.point i) (send v b x) ≤ 2*(M.guard*J.finalScale F.ratio.val i))}

def Clear (M : Model F) (D : Set Atlas.Space) (g : Graph) : Prop :=
  ∀ p ∈ D, ∀ i, M.guard*g.finalScale F.ratio.val i < dist (g.point i) p

theorem pole_mem (v : View F c r) (M : Model F) (hu : 0 < U) (b : Bool) (J : Graph) :
    -v.axis ∈ obstacle v M U b J :=
  ⟨(norm_neg _).trans v.norm_axis,Or.inl ((dist_self _).trans_le
    (mul_pos (Lens.depth_pos F hu) v.pos).le)⟩

theorem absent {D : Set Atlas.Space} (h : Clear M D g) (i : Fin g.word.1) : g.point i ∉ D := by
  intro hi
  have he := h _ hi i
  rw [dist_self] at he
  exact he.not_ge (mul_pos (zero_lt_one.trans_le M.guard_pos) (g.final_pos F.ratio_ge i)).le

theorem exterior (hu : 0 < U) (hf : Folded.Full M g)
    (h : Clear M (obstacle v M U b J) g) : Away v M U 2 g := by
  refine ⟨hf,fun i => (h _ (pole_mem v M hu b J) i).le,?_,two_pos,Observe.diameter v g⟩
  intro i
  exact le_of_not_gt (fun ht => absent h i ⟨g.norm_point i,Or.inl ht.le⟩)

theorem admitted (hu : 0 < U) (hd : 16*(U*F.period) ≤ M.guard)
    (hf : Folded.Full M g) (h : Clear M (obstacle v M U b J) g) :
    Admitted v M U b J g := by
  have hg := exterior hu hf h
  refine ⟨hg,?_⟩
  intro i j
  have hl : 2*(M.guard*J.finalScale F.ratio.val i) < dist (J.point i) (site v b g j) := by
    apply lt_of_not_ge
    intro he
    refine absent h j ⟨g.norm_point j,Or.inr ⟨i,?_⟩⟩
    rw [(controlled hu hg b j).2.2] at he
    exact he
  apply lt_of_not_ge
  intro he
  obtain ⟨ha,hb⟩ := pull (b := b) hu hd hg j (J.norm_point i)
    (by linarith only [hl,he])
  have hq : back v b (J.point i) ∈ obstacle v M U b J := by
    refine ⟨Atlas.chart_norm ..,Or.inr ⟨i,?_⟩⟩
    rw [ha,dist_self]
    exact mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans M.guard_pos)
      (J.final_pos F.ratio_ge i).le)
  exact (h _ hq j).not_ge hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone
end
