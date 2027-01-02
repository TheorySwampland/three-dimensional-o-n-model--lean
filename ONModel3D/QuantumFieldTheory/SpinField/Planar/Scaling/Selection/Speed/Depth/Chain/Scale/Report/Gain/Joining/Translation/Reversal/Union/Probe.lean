module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Split

/-! Check the pulled-back tests on single priced states. This requires measurability of the channel, without variation continuity of its dependence on the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Circuit.Board (RoomFor)
open Mark.Tree (nodes)
open scoped Classical
variable {κ I Z J B : Type} {F : Frame κ} {u r : ℝ} {X Y W : Finset Site}
    (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
local notation "Left" => State I Z F u r X
local notation "Right" => State J B F u r Y
local notation "Both" => State I Z F u r (combinedSet X Y)
open Acceleration.Start (Channel damp price_damp width_lower width_upper width_zero)
open Slot (price price_pos)
open Activation.Record.Union (tensor parallel split idle combine rate rows rows_run rows_push)
variable {η θ : Wide} {D₀ D₁ D₂ : ℝ} {k n p q : ℕ}
    (D : Record F (State I Z F u r X) η θ D₀ W)
    (E : Record F (State J B F u r Y) η θ D₁ W)
    (R : Record F (State I Z F u r (X ∪ Y)) η θ D₂ W)
set_option maxHeartbeats 400000
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable {D E R h} (s : Separate h D E R)
include s

theorem Separate.probe_of_point {f : N Both →ₗ[ℝ] ℝ}
    (ht : Tested f)
    (hp : ∀ x y : Both, x.1 = y.1 → tracked x = tracked y →
      nodes x.2.2.val = nodes y.2.2.val →
      f (R.atom (R.level n k) x) = f (R.atom (R.level n k) y)) :
    atTest R n k f := by
  obtain ⟨T,hT⟩ := ht
  refine ⟨T,?_,LinearMap.ext fun x => hT x⟩
  intro x y hl ht hn
  have he := hp x y hl ht hn
  simp only [hT,Record.atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,s.joined] at he
  exact he

theorem Separate.pass (hk : k < n) (f : N Both →ₗ[ℝ] ℝ) (hf : atTest R n (k+1) f) :
    atTest R n k (f.comp ((R.operation n).relax k).toLinearMap) := by
  obtain ⟨T,hT,rfl⟩ := hf
  apply s.probe_of_point
  · change Tested (fun x => N.eval _ (R.pass (max n W.card) x) T)
    simp only [Record.pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  intro x y hl ht hn
  change N.eval _ ((R.operation n).relax k (R.atom _ x)) T =
    N.eval _ ((R.operation n).relax k (R.atom _ y)) T
  rw [R.relax_atom hk,R.relax_atom hk]
  simp only [Record.atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,s.joined]
  exact hT x y hl ht hn

theorem Separate.exit (n k : ℕ) {T : Table.Map Both} (hT : Trace.symmetric η T) :
    atTest R n k ((functional T).comp (R.exit n k)) := by
  apply s.probe_of_point
  · change Tested (fun x => N.eval _ (R.lower
      (show η.val ≤ (R.level n k).val from width_lower ..) x) T)
    simp only [Record.lower,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  intro x y hl ht hn
  let he : η.val ≤ (R.level n k).val := width_lower ..
  change N.eval _ (R.lower he (R.atom _ x)) T =
    N.eval _ (R.lower he (R.atom _ y)) T
  rw [R.lower_atom,R.lower_atom]
  simp only [Record.atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,s.joined]
  exact hT x y hl ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
