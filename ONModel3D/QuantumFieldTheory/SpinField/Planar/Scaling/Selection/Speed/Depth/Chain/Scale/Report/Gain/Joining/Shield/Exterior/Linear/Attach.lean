module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Point

/-! Move a fixed exterior subdiagram into the local input. All tests on the remaining exterior keep their original values. -/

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

variable (h₀ : RoomFor r u u u X Y₀ H) (h₁ : RoomFor r u u u H Y₁ V)
    (h : RoomFor r u u u X Y V) (a : Wide)
    (μ : Input F u r X) (z₀ : Fiber F u r Y₀) (z₁ : Fiber F u r Y₁)

def attach : Input F u r H := fun i => h₀.glue a (μ i) (point a z₀)

theorem attach_value (P : Reading F u r V) (hp : ∀ j, Stack.Symmetric a (P a j))
    (z : Fiber F u r Y) (he : nodes z.val = nodes z₀.val ∪ nodes z₁.val) (m : ℕ) :
    value h₁ a (attach h₀ a μ z₀) (point a z₁) P m =
      value h a μ (point a z) P m := by
  refine Precision.Shuffle.congr fun i j _ => ?_
  rw [attach,pair_point,pair_point,← pair_glue,pair_point]
  apply congrArg (N.eval _ (μ i))
  refine Table.ext fun w => ?_
  change Slot.price F a.val z₀.val * view h₀ a z₀
    (Slot.price F a.val z₁.val • view h₁ a z₁ (P a j)) w =
      Slot.price F a.val z.val * view h a z (P a j) w
  apply mul_left_cancel₀ (price_pos F a.val w.val).ne'
  rw [mul_left_comm,view_price,mul_left_comm (Slot.price F a.val w.val),view_price]
  let y := h₀.joined (w,z₀)
  change Slot.price F a.val y.val *
    (Slot.price F a.val z₁.val * view h₁ a z₁ (P a j) y) = _
  rw [mul_left_comm,view_price]
  apply hp j
  refine (nodes_join ..).trans ?_
  have h₃ : nodes (h.joined (w,z)).val = nodes w.val ∪ nodes z.val := nodes_join ..
  rw [h₃,he]
  change (nodes (h₀.joined (w,z₀)).val ∪ nodes z₁.val) = _
  exact (congrArg (· ∪ nodes z₁.val) (nodes_join ..)).trans (union_assoc ..)

theorem Silent.attach {a : Wide} {m : ℕ} {T : Tables F u r}
    (ht : Coherent η T) (ha : η.val ≤ a.val)
    (hz : Z ⊆ H) (hd : Disjoint Z Y₀) (he : Silent T a Z μ m) :
    Silent T a H (Collar.attach h₀ a μ z₀) m := by
  intro U W hd' h' ν j hj
  refine value_point h' a _ _ j (ht.invariant ha) (fun z => ?_) ν
  have h₁ : RoomFor r u u u Y₀ U (Y₀ ∪ U) :=
    ⟨subset_union_left,subset_union_right,le_rfl,le_rfl,fun i hi => h'.gap i (h₀.snd hi)⟩
  have hx : RoomFor r u u u X (Y₀ ∪ U) W := by
    refine ⟨h₀.fst.trans h'.fst,union_subset (h₀.snd.trans h'.fst) h'.snd,
      le_rfl,le_rfl,fun i hi l hl => ?_⟩
    rcases mem_union.mp hl with h₁|h₂
    · exact h₀.gap i hi l h₁
    exact h'.gap i (h₀.fst hi) l h₂
  rw [attach_value h₀ h' hx a μ z₀ z (T W) (ht.invariant ha)
    (h₁.joined (z₀,z)) (nodes_join ..)]
  exact he (disjoint_union_right.mpr ⟨hd,Disjoint.mono_left hz hd'⟩) hx _ j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
