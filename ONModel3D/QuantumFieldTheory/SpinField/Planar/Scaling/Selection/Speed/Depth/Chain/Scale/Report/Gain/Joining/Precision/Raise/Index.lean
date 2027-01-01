module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Budget

/-! Index the optional parent corrections inside the actual output alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Lift (Vacant)
variable {M : Finset Site}

def marked (Y Z : Finset Site) : Finset ↥Y := Y.attach.filter fun i => i.val ∈ Z

theorem marked_card (hZ : Z ⊆ Y) : (marked Y Z).card = Z.card := by
  have he : (marked Y Z).image Subtype.val = Z := by
    ext z
    exact ⟨fun hz => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2,fun hz =>
      mem_image.mpr ⟨⟨_,hZ hz⟩,mem_filter.mpr ⟨mem_attach ..,hz⟩,rfl⟩⟩
  exact (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card he)

def missing (m : ℕ) (D V : Finset (Finset Site)) :=
  marked (output m D) (output m (D \ V))

theorem missing_card (hv : Vacant m M V D) : (missing m D V).card = (D \ V).card := by
  have he : output m (D \ V) ⊆ output m D := by
    intro y hy
    obtain ⟨X,hX,hx⟩ := Register.mem_output.mp hy
    exact Register.mem_output.mpr ⟨X,(mem_sdiff.mp hX).1,hx⟩
  exact (marked_card he).trans (marker_count hv)

theorem missing_nonempty (hv : Vacant m M V D) (hne : V ≠ D) :
    (missing m D V).Nonempty := by
  rw [← card_pos,missing_card hv,← marker_count hv]
  exact card_pos.mpr (hv.nonempty hne)

theorem missing_self (m : ℕ) (D : Finset (Finset Site)) : missing m D D = ∅ := by
  simp [missing,marked,Register.output]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
