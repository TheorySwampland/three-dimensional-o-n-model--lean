module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Point

/-! Compare the schedules at two total degrees. Width transport commutes separately with the unchanged branch and each marked insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

open Letter.Period.Magnetic.Initial (Tested)
namespace Bound
variable (h : Bound η θ h₀ B K)

theorem lower_relax (hl : l ≤ n) (hk : k < l) (x : N W) :
    lower (h.level l (k+1)) (h.level n (k+1)) ((h.operation n).relax k x) =
      (h.operation l).relax k (lower (h.level l k) (h.level n k) x) := by
  exact (lower_trans (h.level_le hl hk) (h.relaxed (hk.trans_le hl)) x).trans
    (lower_trans (h.relaxed hk) (h.level_le hl hk.le) x).symm

theorem lower_insert (hd : Natural η θ K) (hl : l ≤ n) (hk : k < l) (i : ℕ) (x : N W) :
    lower (h.level l (k+1)) (h.level n (k+1)) ((h.operation n).insert k i x) =
      (h.operation l).insert k i (lower (h.level l k) (h.level n k) x) := by
  have h₁ : k < max n h₀ := by omega
  have h₂ : k < max l h₀ := by omega
  apply N.ext
  intro f
  let L := fun y => N.eval W (lower (h.level l (k+1)) (h.level n (k+1))
    ((h.operation n).insert k i y)) f
  let J := fun y => N.eval W ((h.operation l).insert k i
    (lower (h.level l k) (h.level n k) y)) f
  have hL : Tested L := by
    simp only [L,operation,dite_eq_left h₁,lower,N.eval_push,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,dite_eq_left h₂,lower,Channel.push_eval,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (tested_atom (a := h.level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [h.insert_atom (hk.trans_le hl),lower_atom (h.level_le hl hk.le),h.insert_atom hk]
  exact congrArg (fun μ => N.eval W μ f)
    (hd _ _ (width_lower ..) (h.level_le hl hk) (width_upper ..) i w)

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
