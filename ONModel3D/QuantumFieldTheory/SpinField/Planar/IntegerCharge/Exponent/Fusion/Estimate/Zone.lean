module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! Both mediators lie within the larger radius about the first
anchor. Their combined diameter is bounded even if some endpoints
coincide. Only the widths of the two exterior pairs must be positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Quad (d d_pos d_symm d_triangle)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q T U : Pair} {H C s t R : ℝ}

namespace Zone

variable (hz : Zone H s t R P Q T U)
include hz

theorem middle : 0 < t := hz.pos.trans_le hz.order

theorem remote : 0 < R := hz.middle.trans_le hz.last

theorem width_pos : 0 < width P := d_pos hz.inner

theorem far_pos : 0 < width Q := d_pos hz.outer

theorem lower {u : Point 2} (hu : u ∈ ends T ++ ends U) : s ≤ d P.1 u :=
  (List.mem_append.mp hu).elim (fun h => (hz.near u h).1)
    (fun h => hz.order.trans (hz.mid u h).1)

private theorem upper {u : Point 2} (hu : u ∈ ends T ++ ends U) : d P.1 u ≤ H*t :=
  (List.mem_append.mp hu).elim
    (fun h => (hz.near u h).2.trans (mul_le_mul_of_nonneg_left hz.order (zero_le_one.trans hz.scale)))
    (fun h => (hz.mid u h).2)

theorem width_le {u v : Point 2} (hu : u ∈ ends T ++ ends U) (hv : v ∈ ends T ++ ends U) :
    d u v ≤ 2*H*t := by
  refine (d_triangle u v P.1).trans ?_
  rw [d_symm u P.1, mul_assoc, two_mul]
  exact add_le_add (hz.upper hu) (hz.upper hv)

theorem anchor_le {i : Point 2} (hi : i ∈ ends U) : d P.1 i ≤ 2*H*t := by
  rw [mul_assoc]
  exact (hz.mid i hi).2.trans
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hz.scale) hz.middle.le) one_le_two)

theorem clear {u v : Point 2} (hu : u ∈ ends T ++ ends U) (hv : v ∈ ends T ++ ends U) :
    Clear R Q (u,v) :=
  ⟨(hz.far u hu).1,(hz.far v hv).1,(hz.far u hu).2,(hz.far v hv).2⟩

end Zone

theorem left_pos (_h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) : 0 < left Δ α C s P := by
  have hC := zero_lt_one.trans_le hb.one
  have hs := hz.pos
  have hw := hz.width_pos
  unfold left green
  positivity

theorem right_pos (_h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) : 0 < right Δ α C H t R Q := by
  have hC := zero_lt_one.trans_le hb.one
  have hH := zero_lt_one.trans_le hz.scale
  have ht := hz.middle
  have hR := hz.remote
  have hw := hz.far_pos
  unfold right green
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
