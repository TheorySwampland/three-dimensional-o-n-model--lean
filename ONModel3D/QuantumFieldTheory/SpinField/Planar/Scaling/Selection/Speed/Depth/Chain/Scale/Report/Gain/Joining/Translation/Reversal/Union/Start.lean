module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Follows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal

/-! Compare the two degree-zero histories on priced symmetric tests. All positive internal jet indices vanish before the first insertion. -/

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
open Precision.Shuffle (splitAt follows coefficient series merge_zero)
variable {D E R h}
    {x : ℕ → N (State I Z F u r X)} {y : ℕ → N (State J B F u r Y)}
    {z : ℕ → N (State I Z F u r (X ∪ Y))}

def Glued (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
    (x : ℕ → N Left) (y : ℕ → N Right) (z : ℕ → N Both) : Prop :=
  ∀ l f, symmetric a f → N.eval _ (z l) f =
    ∑ i ∈ range (l+1), N.eval _ (N.product (x i) (y (l-i))) (dual h a f)

variable (D E R)
theorem Glued.start (h₀ : Glued h θ x y z) (n l m : ℕ)
    (f : N Both →ₗ[ℝ] ℝ) (hf : atTest R n 0 f) :
    f (R.history z n l 0 m) = f (Precision.Shuffle.union (thread h D E R n)
      (D.history x n) (E.history y n) l 0 m) := by
  obtain ⟨T,hT,rfl⟩ := hf
  rw [show R.level n 0 = θ from width_zero ..] at hT
  rw [Precision.Shuffle.union]
  simp only [merge_zero,series,splitAt,Record.history]
  by_cases hm : m = 0
  · subst m
    simp only [Nat.zero_add,sum_range_one,Nat.sub_zero,ite_true,map_sum,thread_zero]
    change N.eval _ (z l) T = ∑ i ∈ range (l+1),
      N.eval _ (combineAt h θ (N.product (x i) (y (l-i)))) T
    simpa only [combine_eval] using h₀ l T hT
  simp only [ite_eq_right hm,map_zero]
  symm
  suffices e : (∑ i ∈ range (l+1), ∑ j ∈ range (m+1), thread h D E R n 0 0
      (if j = 0 then x i else 0) (if m-j = 0 then y (l-i) else 0)) = 0 by rw [e,map_zero]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · rw [hj,Nat.sub_zero,ite_eq_right hm,map_zero]
  rw [ite_eq_right hj,map_zero,LinearMap.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
