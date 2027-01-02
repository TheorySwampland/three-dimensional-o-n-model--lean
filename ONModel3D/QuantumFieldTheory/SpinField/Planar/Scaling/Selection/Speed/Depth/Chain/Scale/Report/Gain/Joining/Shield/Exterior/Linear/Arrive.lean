module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Located

/-! After one step the full exterior table is tested only on the previous support with at most one additional address. The unmarked program inherits this from its marked parent. -/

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

open Acceleration.Support (Carrier)
open Acceleration.Start (entry tag chart)
open Precision.Seed (valid)

theorem arrival_zero {D : Bare F u r R η θ B} (hd : D.Located)
    (hy : Y ⊆ R) (i : ℕ) (w : Fiber F u r Y)
    (f : Table.Map (Fiber F u r R))
    (he : ∀ A : Finset Site, A.card ≤ 1 → ∀ h : Y ∪ A ⊆ R,
      ∀ z : Fiber F u r (Y ∪ A), f (enlarge h z) = 0) :
    N.eval _ ((plain D).run a i (enlarge hy w)) f = 0 := by
  rw [plain,N.eval_reindex]
  apply hd a i (entry hy w)
  rintro ⟨p,z⟩ hz
  rw [N.pre_apply]
  change z ∈ valid (if p ∈ R then insert p Y else Y) at hz
  by_cases hp : p ∈ R
  · rw [ite_eq_left hp] at hz
    have hs : Y ∪ {p} = insert p Y := by ext; simp
    have hx : Y ∪ {p} ⊆ R := hs.symm ▸ hz.1
    have hm : Carrier F u r (Y ∪ {p}) z.val := hs.symm ▸ hz.2
    exact he {p} (by simp) hx ⟨z.val,hm⟩
  rw [ite_eq_right hp] at hz
  have hx : Y ∪ ∅ ⊆ R := by simpa using hy
  have hm : Carrier F u r (Y ∪ ∅) z.val := by simpa using hz.2
  exact he ∅ (by simp) hx ⟨z.val,hm⟩

theorem Step.move_zero (s : Step η θ) {D : Program F u r η θ B}
    (hd : (D R).Located) (hy : Y ⊆ R) (i : ℕ)
    (ν : Space F u r Y) (f : Table.Map (Fiber F u r R))
    (he : ∀ A : Finset Site, A.card ≤ 1 → ∀ h : Y ∪ A ⊆ R,
      ∀ z : Fiber F u r (Y ∪ A), f (enlarge h z) = 0) :
    N.eval _ ((s.move D hy i).push ν) f = 0 := by
  rw [Channel.push_eval]
  have h : (s.move D hy i).testTable f = 0 := by
    refine Table.ext fun w => ?_
    rw [s.move_apply,arrival_zero hd hy i w f he,mul_zero]
    rfl
  rw [h,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
