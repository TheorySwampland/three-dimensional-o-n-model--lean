module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Image
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Adding a chain with its first sphere above the cutoff leaves the
old covered sets unchanged. Beyond the cutoff, the whole family
fits in one growing cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

open Atlas MeasureTheory Set

theorem no_new_cover (hw : Anchor w) (n : ℕ) (ha : s < hw.factor*a.val) (hr : r ≤ s) :
    Gap.cover (grow w hw a n g).point (grow w hw a n g).initialScale r =
      Gap.cover g.point g.initialScale r := by
  cases n with
  | zero => rfl
  | succ n =>
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,hz⟩ := Set.mem_iUnion.mp hz
      change Fin (g.word.1+1) at i
      cases i using Fin.cases with
      | zero =>
        rw [first] at hi
        exact (ha.not_ge (hi.trans hr)).elim
      | succ i =>
        rw [next_initial] at hi
        rw [next_point] at hz
        exact Set.mem_iUnion.mpr ⟨i,hi,hz⟩
    intro hz
    obtain ⟨i,hi,hz⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨i.succ,?_,?_⟩
    · rwa [next_initial]
    rwa [next_point]

theorem no_new_gap (hw : Anchor w) (n : ℕ) (ha : s < hw.factor*a.val) :
    (grow w hw a n g).gap s = g.gap s := by
  unfold Graph.gap Gap.total
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  unfold Gap.density Gap.mass
  rw [no_new_cover hw n ha hr.2]

theorem cap (hw : ‖w‖ = 1) (h : ∀ i, dist (g.point i) w ≤ L*s)
    (hl : 0 ≤ L) (hs : 0 < s) (hr : s ≤ r) :
    g.gap r ≤ g.gap s + rootCost L * log (r/s) := by
  let Z : Reference.Gas Unit := ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩
  have he := enlarge (Pressure.Geometry.single (H := Z) ()) (p := fun _ => w)
    (fun _ => hw) (H := 0) (fun _ _ _ => by simp)
    (fun i => ⟨(),Finset.mem_singleton_self _,h i⟩) g.initial_pos hl le_rfl hs hr
  simpa only [edgeCost,mul_zero,zero_mul,add_zero] using! he

theorem growth (hw : Anchor w) (n : ℕ) (ha : s < hw.factor*a.val)
    (h : ∀ i, dist (g.point i) w ≤ L*s) (hl : 0 ≤ L) (hs : 0 < s) (hr : s ≤ r) :
    (grow w hw a n g).gap r ≤ g.gap s + rootCost L * log (r/s) := by
  rw [← no_new_gap hw n ha]
  refine cap hw.unit ?_ hl hs hr
  intro i
  cases n with
  | zero => exact h i
  | succ n =>
    change Fin (g.word.1+1) at i
    cases i using Fin.cases with
    | zero =>
      rw [head,dist_self]
      exact mul_nonneg hl hs.le
    | succ i =>
      rw [next_point]
      exact h i

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
