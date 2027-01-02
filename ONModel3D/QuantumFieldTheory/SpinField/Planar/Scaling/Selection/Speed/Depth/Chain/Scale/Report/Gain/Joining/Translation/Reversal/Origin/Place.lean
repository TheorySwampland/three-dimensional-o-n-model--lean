module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Rest

/-! Relate each rest product to the passive letters of its original word, restricting the word only after the sites have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

variable {T : Finset Site} {A E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Start.Source F ((scale F ℓ).val*(1/2+δ)) (scale F ℓ).val η E)
    (J : Site → A → E →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : A → Slot.Mass F u) (x : ↥T → A)

def subword (h : X ⊆ T) (x : ↥T → A) : ↥X → A :=
  fun i => x ⟨i.val,h i.property⟩

def placed (η : Wide) (U : A → Slot.Mass F u) (_ : Site) (a : A) :=
  Shrink.push ℓ g.small g.protect η (U a)

def fill (U : A → Slot.Mass F u) (x : ↥T → A) : Input F u (v₀) (r₀) ∅ :=
  Action.packed 0 (fun _ => 0) (fun i => if hi : i ∈ T then U (x ⟨i,hi⟩) else 0)

theorem rest_eq (hy : Y ⊆ T) :
    restGraph g S.small η Y (fill (ℓ := ℓ) (δ := δ) U x) =
      background S (placed g η U) (rest Y) (subword hy x) := by
  unfold restGraph background
  refine congrArg _ (funext fun i => ?_)
  change Shrink.push ℓ g.small g.protect η (if h : (rest Y i).val ∈ T then
    U (x ⟨(rest Y i).val,h⟩) else 0) = _
  rw [dite_eq_left (hy (rest Y i).property)]
  rfl

def outsideWord (h : Y ⊆ T) (x : ↥T → A) (i : Fin Y.card) :=
  x ⟨_,h (Y.equivFin.symm i).property⟩

theorem idle_eq (η : Wide) (hy : Y ⊆ T) :
    Action.idle g l η Y (fill (ℓ := ℓ) (δ := δ) U x) =
      Precision.Raise.idle g η l.small l.lattice U Y (outsideWord hy x) := by
  unfold Action.idle Precision.Raise.idle
  refine congrArg _ (funext fun i => ?_)
  change Support.toSingle (r₀) (if h : (Y.equivFin.symm i).val ∈ T then
    U (x ⟨(Y.equivFin.symm i).val,h⟩) else 0) = _
  rw [dite_eq_left (hy (Y.equivFin.symm i).property)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
