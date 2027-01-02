module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Arrive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Point

/-! It suffices to test a single exterior move against points with a support enlarged by at most one. The claim covers arbitrary signed exterior inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {H A Z U Y₀ Y₁ : Finset Site} {n : ℕ}

open Acceleration.Support (point)
open Precision.Shuffle (splitAt)

theorem Step.moved (s : Step η θ) {D : Program F u r η θ B}
    (hd : (D R).Located) (hy : Y ⊆ R) (h : RoomFor r u u u X R V)
    (i : ℕ) (μ : Input F u r X) (ν : Space F u r Y)
    (P : Reading F u r V) (hp : ∀ j, Stack.Symmetric s.b (P s.b j)) (m : ℕ)
    (he : ∀ A : Finset Site, A.card ≤ 1 → ∀ hA : Y ∪ A ⊆ R,
      ∀ z : Fiber F u r (Y ∪ A),
      value (right_room h hA) s.b μ (point s.b z) P m = 0) :
    value h s.b μ ((s.move D hy i).push ν) P m = 0 := by
  rw [value_exterior h s.b μ P m hp]
  refine s.move_zero (D := D) hd hy i ν _ fun A ha hA z => ?_
  have hz := he A ha hA z
  rw [← point_congr h s.b μ P m (right_room h hA) hp (enlarge hA z) z rfl,
    exterior_point h s.b μ P m hp] at hz
  exact (mul_eq_zero.mp hz).resolve_left (price_pos ..).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
