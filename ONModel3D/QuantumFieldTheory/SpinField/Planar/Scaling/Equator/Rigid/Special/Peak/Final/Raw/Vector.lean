module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Kernel
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Tactic.Linarith

/-! Regard the unit-box family of probes as a continuous map into
the Banach space of bounded continuous physical tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology BoundedContinuousFunction

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile.Regular

variable {P : Tile} {L : ℝ} {q : Point 2}
variable (e : Regular P B L q)
include e

theorem kernel_fixed (x : Point 2) : Continuous (P.kernel x) := by
  have h : Continuous (fun w : Point 2 => (x,w)) := continuous_const.prodMk continuous_id
  change Continuous (Function.uncurry P.kernel ∘ fun w : Point 2 => (x,w))
  exact e.kernel_continuous.comp h

def vector (x : Point 2) : Point 2 →ᵇ ℝ :=
  ofCompactSupport (P.kernel x)
    (e.kernel_fixed x)
    (HasCompactSupport.intro (isCompact_closedBall (B • q) B)
      fun _ hw => not_not.mp fun hn => hw (e.kernel_support x hn))

theorem vector_apply (x w : Point 2) : e.vector x w = P.kernel x w := rfl

theorem vector_zero (hx : 1 ≤ ‖x‖) : e.vector x = 0 := by
  ext w
  exact kernel_zero hx w

theorem vector_continuous : Continuous e.vector := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  let K := closedBall (B • q) B
  let W := {p : Point 2 × Point 2 | ‖P.kernel p.1 p.2-P.kernel x p.2‖ < ε/2}
  have hc : Continuous (P.kernel x) := (e.vector x).continuous
  have ho : IsOpen W :=
    isOpen_lt (e.kernel_continuous.sub (hc.comp continuous_snd)).norm continuous_const
  have hi : {x} ×ˢ K ⊆ W := by
    rintro ⟨y,w⟩ ⟨hy,_⟩
    change y = x at hy
    change ‖P.kernel y w-P.kernel x w‖ < _
    rw [hy,sub_self,norm_zero]
    exact half_pos hε
  obtain ⟨U,V,hu,_,hx,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) ho hi
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp hu x (hx rfl)
  refine ⟨δ,hδ,fun {y} hy => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    fun w => ?_) (half_lt_self hε)
  change ‖P.kernel y w-P.kernel x w‖ ≤ ε/2
  by_cases hw : w ∈ K
  · exact le_of_lt (show ‖P.kernel y w-P.kernel x w‖ < ε/2 from he (a := (y,w)) ⟨h hy,hv hw⟩)
  have hz (y) : P.kernel y w = 0 := not_not.mp fun hn => hw (e.kernel_support y hn)
  rw [hz,hz,sub_self,norm_zero]
  exact (half_pos hε).le

theorem vector_compact : HasCompactSupport e.vector :=
  HasCompactSupport.intro (isCompact_closedBall (0:Point 2) 1) fun x hx =>
    e.vector_zero (le_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hx))

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
