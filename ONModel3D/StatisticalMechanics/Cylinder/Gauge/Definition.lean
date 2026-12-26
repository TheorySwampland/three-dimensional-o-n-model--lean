module

public import ONModel3D.StatisticalMechanics.Cylinder.Facing.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Bias.Removal

/-! Use a rotation representative continuous at the direction selected by the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

def opposite (x : Spin N) : Spin N :=
  ⟨-x.val, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_eq_of_mem_sphere x]⟩

theorem continuous_opposite (N : ℕ+) : Continuous (opposite (N := N)) :=
  continuous_subtypeVal.neg.subtype_mk (fun x => (opposite x).property)

theorem opposite_val (x : Spin N) : (opposite x).val = -x.val := rfl

theorem opposite_twice (x : Spin N) : opposite (opposite x) = x :=
  Subtype.ext (neg_neg _)

theorem act_opposite (g : GroupO N) (x : Spin N) :
    act g (opposite x) = opposite (act g x) :=
  Subtype.ext (map_neg (orthogonal g) x.val)

/-- A representative taking the observed direction to the first axis.
It is the identity at that axis and smooth in its neighborhood. -/
def adjust (x : Spin N) := pick (opposite (north N)) * (pick (opposite x))⁻¹

theorem measurable_adjust (N : ℕ+) : Measurable (adjust (N := N)) :=
  measurable_const.mul ((measurable_pick N).comp (continuous_opposite N).measurable).inv

theorem adjust_north (N : ℕ+) : adjust (north N) = 1 := mul_inv_cancel _

theorem pick_cancel (v : Spin N) : act (pick v)⁻¹ v = north N := by
  calc
    _ = act (pick v)⁻¹ (act (pick v) (north N)) := by rw [act_north, pick_spec]
    _ = north N := by rw [← act_mul, inv_mul_cancel, act_one]

theorem adjust_spec (x : Spin N) : act (adjust x) x = north N := by
  have hu : opposite (act (adjust x) x) = opposite (north N) := by
    rw [← act_opposite, adjust, act_mul, pick_cancel, act_north, pick_spec]
  simpa only [opposite_twice] using congrArg opposite hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
