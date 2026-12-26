module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row

/-! The quadratic envelope pays for each fixed row and all distances
above a given cutoff. Points of contact with the true radial reading
supply arbitrarily small admissible shells for the odd projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter Scaling
open Scaling.Collision.Ring (Gauge Control BoxBound row_bound_at)
open Scaling.FirstZero.Orbit (Cycle)
open scoped Topology

variable {ν : History.State} (A : Sample.Family ν) {q : Cycle}
  (ho : Sample.Recurrent A q)

def gauge (ho : Sample.Recurrent A q) : Gauge :=
  let h := shape A ho.visits.centre
  ⟨q.main.val,envelope (profile A q.main),profile A q.main,q.main.property,
    fun {_} => h.envelope_pos,fun {_} => h.pos⟩

theorem bound : BoxBound ν A.z (gauge A ho) :=
  ⟨217,by norm_num,fun _ hr => box_bound A ho.visits.centre (shape A ho.visits.centre) hr⟩

theorem control : Control ν A.z (gauge A ho) := by
  have h := shape A ho.visits.centre
  refine ⟨A.calibrate.free,fun {_ _} => h.envelope_anti,h.anti,fun {_} => h.le_envelope,
    fun {_} => h.factor4,?_,?_,h.continuous,fun {_} => edge_bound A h,?_,
    row_bound_at A.calibrate.free (bound A ho) (fun {_ _} => h.envelope_anti)⟩
  · apply tendsto_atTop_mono' _ _ (singular A ho)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.le_envelope hr
  · intro t ht
    obtain ⟨r,hr,hrt,he⟩ := h.record ht
    exact ⟨r,hr,hrt,fun {_} => h.record_le hr he⟩
  intro x y hxy ε he
  obtain ⟨δ,hδ,hb⟩ := link_near A q.main hxy (half_pos he)
  exact ⟨δ,hδ,hb.mono fun _ h i j hi hj => (h i j hi hj).trans_lt (half_lt_self he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
end
