module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Shrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every narrowed input lies in the actual graph space of
its cell. The separation and support estimates retain the pole
and the period lattice exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

namespace Narrow

variable (h : Narrow M F' s a) (z : Anchor v) (w : Slot.Local F' u)
    {l : ℝ} {I : Type} {p : I → Space} {x : I}

theorem guard (M : Model F) (z : Anchor v) (ρ : Spacing) (g : Flow.Family)
    (i : Fin g.1) :
    M.guard*(realize z ρ g).finalScale F.ratio.val i ≤
      ρ.val*(M.guard*(g.2 i).last F.ratio.val) := by
  rw [finalScale,mul_left_comm ρ.val]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (mul_pos ρ.property ((g.2 i).last_pos F.ratio_ge)).le (Atlas.unit_le _))
    (zero_le_one.trans M.guard_pos)

include h in
theorem clear (hu : u < 1/2) (hr : ρ.val ≤ 1/4) (hw : Plain w.val) :
    (realize z ρ (Micro.shrink s a w.val)).Protected M.guard F.ratio.val := by
  intro i j hij
  left
  let g := Micro.shrink s a w.val
  have h1 := guard M z ρ g i
  have h2 := guard M z ρ g j
  have h3 := mul_lt_mul_of_pos_left (h.apart w hw i j hij) ρ.property
  change _ < dist (Atlas.chart z.pole ((realize z ρ g).word.2 i).center)
    (Atlas.chart z.pole ((realize z ρ g).word.2 j).center)
  erw [cell z ρ g i,cell z ρ g j]
  refine lt_of_lt_of_le ?_ (Patch.rate z hr (h.bounded w hu i) (h.bounded w hu j))
  change M.guard*(realize z ρ g).finalScale F.ratio.val i +
    M.guard*(realize z ρ g).finalScale F.ratio.val j <
      1/5*(ρ.val*radius ((g.2 i).center-(g.2 j).center))
  linarith only [h1,h2,h3]

include h in
theorem reach (hu : u < 1/2) (ρ : Spacing) (i : Fin w.val.1) :
    let g := realize z ρ (Micro.shrink s a w.val)
    dist (g.point i) v + M.guard*g.finalScale F.ratio.val i ≤ ρ.val/8 := by
  let g := Micro.shrink s a w.val
  change dist (Atlas.chart z.pole ((realize z ρ g).word.2 i).center) v + _ ≤ _
  erw [cell z ρ g i]
  refine (add_le_add (Patch.close z ρ (g.2 i).center) (guard M z ρ g i)).trans ?_
  have hp := mul_pos (zero_lt_one.trans_le M.guard_pos) ((g.2 i).last_pos F.ratio_ge)
  have he : radius (g.2 i).center + 5*(M.guard*(g.2 i).last F.ratio.val) < 1/8 :=
    h.small_size w hu i
  rw [← mul_add,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) ρ.property.le

include h in
theorem valid (z : Anchor (p x)) (hu : u < 1/2) (hr : ρ.val ≤ 1/4)
    (ht : ∃ j : ℤ, ρ.val = F.period^j) (hs : ρ.val/8 ≤ M.radius*l) (hw : Plain w.val) :
    M.Valid p l {x} (realize z ρ (Micro.shrink s a w.val)) := by
  let g := Micro.shrink s a w.val
  let G := realize z ρ g
  have ht' := Micro.tuned s h.tuned w.property.2.1
  have hp : F.Tuned g := by
    intro i
    exact Slot.tuned_of_power F (p := F'.octave (g.2 i).first)
      (by rw [h.period]; exact (ht' i).symm)
  refine ⟨?_,h.clear z w hu hr hw,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := ht
    exact Letter.Period.Magnetic.Placement.tuned_place z.center ρ hj hp
  · intro i
    have he := dist_triangle (p x) (G.point i) (-z.pole)
    rw [dist_comm (p x) (G.point i)] at he
    change M.guard*G.finalScale F.ratio.val i ≤ dist (G.point i) (-z.pole)
    have hh : dist (G.point i) (p x) + M.guard*G.finalScale F.ratio.val i ≤ ρ.val/8 :=
      h.reach z w hu ρ i
    linarith only [he,z.length,hr,hh]
  · exact fun i hi => absurd (plain z ρ (Micro.plain s a w.val) i) hi
  exact fun i => ⟨x,mem_singleton_self _,(h.reach z w hu ρ i).trans hs⟩

end Narrow

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
