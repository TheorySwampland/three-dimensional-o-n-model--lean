module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Displace

/-! A change of support commutes with enlargement and
with the display of an ordinary singleton at its own site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
open Support (displace slide shift_one)
open Register (shift_card)
variable {z : Site} {Y : Finset Site}

theorem displace_extend (e : Register.shift z X = Y) (hv : v ≤ u) (μ : Space F v r X) :
    displace e (extend F r hv X μ) = extend F r hv Y (displace e μ) := by
  apply N.ext
  intro f
  simp only [displace,extend,Start.includeCell,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Network.Table.ext fun _ => rfl)

theorem translate_lattice (r : ℝ) (z x : Site) (w : Flow.Family) :
    Letter.Period.Magnetic.Placement.translate (r • embed z)
        (Letter.Period.Magnetic.Placement.translate (r • embed x) w) =
      Letter.Period.Magnetic.Placement.translate (r • embed (z+x)) w := by
  refine congrArg (fun t => (⟨w.1,t⟩ : Flow.Family)) ?_
  funext i
  change Letter.Period.Magnetic.Placement.shift (r • embed z)
    (Letter.Period.Magnetic.Placement.shift (r • embed x) (w.2 i)) =
    Letter.Period.Magnetic.Placement.shift (r • embed (z+x)) (w.2 i)
  rw [map_add,smul_add,add_comm (r • embed z)]
  cases w.2 i <;> simp [Letter.Period.Magnetic.Placement.shift,add_assoc]

theorem displace_move (z x : Site) (μ : Space F u r {0}) :
    displace (shift_one z x) (Start.move F u r x μ) = Start.move F u r (z+x) μ := by
  apply N.ext
  intro f
  simp only [displace,Start.move,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Network.Table.ext fun w => ?_)
  simp only [N.pre_apply]
  apply congrArg f
  apply Subtype.ext
  exact translate_lattice r z x w.val

theorem view_one (x : Site) (w : Activity F u r) :
    view F u r A {x} w = Start.move F u r x (Support.toSingle r (w.1 x)) := by
  rw [view_singleton,singleton_apply]

theorem view_zero (hx : X.card ≠ 1) (w : Sheet Site (Mass F u)) :
    view F u r A X (w,0) = 0 := by
  rw [view]
  split
  · rw [higher_apply]
    exact smul_zero _
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
