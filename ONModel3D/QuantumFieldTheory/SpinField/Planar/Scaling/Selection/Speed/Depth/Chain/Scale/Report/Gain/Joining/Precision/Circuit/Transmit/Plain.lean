module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Batch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Sites

/-! Number the true free-parent child words by their grid digits, preserving both the letter value and the private-array charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Roster (Words)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000

open Calibration.Parent (Central address)
open Calibration.Gap.Array (pad)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {C : Type} (J : Finset (Grid m)) (y : ↥Y)

def digit (i : ↥J) : ↥(Roster.ordinary J Y y) :=
  ⟨address y.val i.val,mem_image_of_mem _ i.property⟩

def digits : ↥J ≃ ↥(Roster.ordinary J Y y) := Equiv.ofBijective (digit J y) (by
  constructor
  · exact fun i j h => Subtype.ext
      (Calibration.Parent.injective y.val (congrArg Subtype.val h))
  intro z
  obtain ⟨i,hi,he⟩ := mem_image.mp z.property
  exact ⟨⟨i,hi⟩,Subtype.ext he⟩)

def privateWord (C : Type) : Words C (Roster.ordinary J Y y) ≃ (↥J → C) :=
  Equiv.arrowCongr (digits J y).symm (Equiv.refl C)

def privateArray (Y : Finset Site) (C : Type) :
    (∀ y, Words C (Roster.ordinary J Y y)) ≃ (↥Y → ↥J → C) :=
  Equiv.piCongrRight fun y => privateWord J y C

theorem private_apply (x : Words C (Roster.ordinary J Y y)) (i : ↥J) :
    privateWord J y C x i = x (digit J y i) := rfl

variable (a₀ : C) (x : Words C U) (hY : ∀ z, Roster.ordinary J Y z ⊆ U)

def visible (hY : ∀ z, Roster.ordinary J Y z ⊆ U) (x : Words C U) :=
  privateArray J Y C (fun z => Roster.pull (hY z) x)

theorem visible_at (i : ↥J) :
    visible J hY x y i = x ⟨address y.val i.val,hY y (digit J y i).property⟩ := rfl

variable [Fintype C] (a : Words C A) (K : Word C m → Law C)

theorem pay (hc : Central J K) (hy : Y ⊆ A) :
    Roster.pay a₀ (fun _ => K) a x y.val =
      (K (pad J a₀ (visible J hY x y))).mass (a ⟨y.val,hy y.property⟩) := by
  have he : K (Roster.word a₀ x m y.val) = K (pad J a₀ (visible J hY x y)) := by
    refine hc _ _ fun i hi => ?_
    have h₀ : address y.val i ∈ U := hY y (digit J y ⟨i,hi⟩).property
    rw [Roster.word,Roster.get_mem _ _ h₀,pad,dite_eq_left hi]
    rfl
  rw [Roster.pay,he,Roster.get_mem _ _ (hy y.property)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
