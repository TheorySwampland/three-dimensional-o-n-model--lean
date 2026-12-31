module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Disclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart

/-! Inspect a smaller closed subtree in the known prefix. A prior
read can belong to either side of the subtree. Across the cut the
daughter letter is already in the prefix, so swapping the two
interiors preserves every prior read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open Layer (Spot Sensor Subtree Issue angles)
open Raw (Probe Evidence Weight Draw)
open Raw.Exchange (Box Access Carries splice)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m}
    {s : List (History.Stage (Word B m × U))} {b : U → B}
    {q : Spot L s.length} {σ : Sensor L} {S : Finset Site} {R : Finset L.Index}

structure Inner (q : Spot L s.length) (σ : Sensor L) (b : U → B)
    (S : Finset Site) (R : Finset L.Index) : Prop where
  inside : neighborhood S ⊆ L.region
  tree : Subtree (Sensor.board σ b) S R (q.known σ b s)
  home : Issue.source q.home ∈ R
  outside : Disjoint R q.middle

namespace Inner

variable (h : Inner q σ b S R)
    {x y : Draw L.region (L.State B U)}

include h in
theorem kept (he : (q.known σ b s).same x y) :
    (q.known σ b s).same x (splice S R x y) := by
  have hc := h.tree.cross he
  refine ⟨fun i hi => ?_,funext fun j => ?_,fun j hj => ?_⟩
  · rw [Raw.Exchange.spin]
    split
    · exact he.raw _ hi
    rfl
  · by_cases hj : j.val ∈ R
    · exact (congrFun he.atom.1 j).trans (common (hc.new hj).atom)
    exact common (hc.old hj).atom
  by_cases hm : Issue.source j ∈ R
  · exact (((q.remembers σ b hj).same he).trans (Issue.agree (hc.new hm))).atom
  exact (Issue.agree (hc.old hm)).atom

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {w : Weight L.region (L.State B U)}

def probe (q : Spot L s.length) (σ : Sensor L) (b : U → B)
    (w : Weight L.region (L.State B U)) (S : Finset Site) : Probe L.region (L.State B U) :=
  { q.probe σ b s w with rim := angles _ (neighborhood S \ S) }

include h in
theorem box {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    (hk : (Sensor.board σ b).Feeds K) :
    Box (probe q σ b w S) S R K where
  inside := h.inside
  collar i hi hn := mem_union_right _ (mem_sdiff.mpr ⟨hi,hn⟩)
  fixed x y he := by
    refine Evidence.same_join.mpr ⟨h.kept (Evidence.same_join.mp he).1,?_⟩
    apply Layer.angles_same.mpr
    intro i hi
    rw [Raw.Exchange.spin,ite_eq_right (mem_sdiff.mp hi).2]
  rows _ _ he := (h.tree.cross (Evidence.same_join.mp he).1).rows hk

include h in
theorem free : Access (Λ := L.region) (probe q σ b w S).extra
    (probe q σ b w S).known S R where
  pins _ _ hi := (notMem_empty _ hi).elim
  code _ _ _ := funext fun j => common (ite_eq_right (disjoint_right.mp h.outside j.property))

include h in
theorem observe (he : (probe q σ b w S).wall.same x y) :
    (probe q σ b w S).read.view (splice S R x y) = (probe q σ b w S).read.view y := by
  have hh := (Evidence.same_join.mp he).1
  apply Evidence.view_eq.mpr
  exact Evidence.same_join.mpr ⟨(h.kept hh).symm.trans hh,
    (Issue.agree ((h.tree.cross hh).new h.home)).symm⟩

end Inner

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
