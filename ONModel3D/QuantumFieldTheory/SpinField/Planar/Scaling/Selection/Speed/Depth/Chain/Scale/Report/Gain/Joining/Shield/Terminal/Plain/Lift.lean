module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Test

/-! Read each strong entry through its actual weak repricing. The two prices represent the same physical field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (Packet)
open Parent (Length Entries)
open Cluster (Scheme site)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A] {B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
open Critical (Spacing)
open Letter.Period.Magnetic.Recovery.Seed (frameAt act_compose slot_nodes)
open Initial.Place (compose)
open Slot (Local)

variable (hp : 0 < u)

variable {T : Space F (r*u) r B →L[ℝ] ℝ}
    (ht : Reading η o Placement.empty T)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

open Initial (Separate product_tested)
open Function

open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)

variable {θ : Wide} (hw : η.val ≤ θ.val)

local notation "R" => reprice (F := F) (le_refl u) hw

theorem sites_repriced (hT : Tested T) :
    Separate (fun x : Fin B.card → Mass F u => T (sites (B := B) g l η (R ∘ x))) := by
  intro x i
  have he (a : Mass F u) : R ∘ Function.update x i a = Function.update (R ∘ x) i (R a) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  obtain ⟨L,hL⟩ := sites_tested g l (η := η) hT (R ∘ x) i
  obtain ⟨U,hU⟩ := reprice_tested (le_refl u) hw L
  refine ⟨U,fun a => ?_⟩
  dsimp only
  rw [he]
  exact (hL _).trans (hU a)

include ht hi in
theorem read_sites (o' : F.Tables) (v : Table.Map F.Tone)
    (hs : Flow.value F.cost F.period_pos o η.width =
      Flow.value F.cost F.period_pos (F.put o' θ.width v) θ.width)
    (Y : Fin B.card → Mass F u) :
    T (sites (B := B) g l η (R ∘ Y)) = Cylinder.read g.protect g.small θ o' v
      ((Cylinder.layout F B hp g.small).product θ g.protect g.small Y) := by
  refine separate_eq θ (sites_repriced g l hw ht.tested)
    (cylinder_tested (B := B) g hp v o' θ) ?_ Y
  intro x
  have he : R ∘ (Slot.point θ ∘ x) = Slot.point η ∘ x :=
    funext fun i => reprice_point (le_refl u) hw (x i)
  rw [he,sites_value g l hp ht hi,hs]
  simp only [Function.comp_def]
  rw [Placement.Layout.product_point,Cylinder.read_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
