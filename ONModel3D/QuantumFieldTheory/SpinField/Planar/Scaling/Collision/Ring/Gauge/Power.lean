module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Ordered.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original homogeneous two-point function is its own price.
All positive radii can be used for inserting an additional shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter
open Collision.Ring (Control homogeneous factor factor_antitone factor_quarter)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem Regular.comparable (h : Regular ν z Δ) {r : ℝ} (_hr : 0 < r) :
    (homogeneous Δ).Comparable r 16 := by
  intro s hs hsr
  exact (factor_antitone (by linarith only [h.lower] : 0 < Δ)
    (by positivity : 0 < s/4) (by linarith only [hsr] : s/4 ≤ r)).trans (factor_quarter h hs)

theorem Regular.control (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    Control ν z (homogeneous Δ) := by
  have hd : 0 < Δ := by linarith only [h.lower]
  refine ⟨h.free,fun {_ _} => factor_antitone hd,fun {_ _} => factor_antitone hd,
    fun _ => le_rfl,fun {_} => factor_quarter h,?_,fun ht => ⟨_,ht,le_rfl,h.comparable ht⟩,
    ?_,fun {_} => Ring.edge_bound h hg,fun {_ _} hx {_} => Ring.link_near h hg hx,
    Ring.row_bound h⟩
  · exact tendsto_rpow_neg_nhdsGT_zero (by linarith only [hd] : -2*Δ < 0)
  intro t ht
  exact Real.continuousAt_rpow_const t _ (Or.inl ht.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
