module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Packet

/-! The unmodified children cost at most one block per input site, even after free corrections. -/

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
open Stress.Fixed.Construction.Mesh.Root.Block (tile)
open Register (support)
open Lift (Vacant marker marked_only)
variable {B M : Finset Site}

theorem Covered.count (h : Covered m Y B) : B.card ≤ Y.card * (box m).card := by
  have hh : B ⊆ Y.biUnion (fun y => tile 0 m y) := fun _ hx => mem_biUnion.mpr (h _ hx)
  refine (card_le_card hh).trans (card_biUnion_le.trans_eq ?_)
  simp [Stress.Fixed.Construction.Mesh.Root.Block.tile,StatisticalMechanics.move]

include g in
theorem child_count (h : Packet H D) (hB : Covered m (output m D) B) :
    B.card ≤ (box m).card * size D := by
  have hs := h.output_card g.nonneg g.large
  have hd := Cluster.size_lower h
  rw [mul_comm]
  exact hB.count.trans (Nat.mul_le_mul_right _ (by omega))

theorem marker_count (hv : Vacant m M V D) :
    (output m (D \ V)).card = (D \ V).card := by
  have ho := (marked_only hv.2.1).2
  exact (card_image_of_injective _ (Lift.marker_injective m)).symm.trans (congrArg card ho)

theorem excess (hv : Vacant m M V D) :
    size V - V.card = size D - D.card := by
  have hh : size (D \ V) = (D \ V).card := by
    have h1 : ∀ X ∈ D \ V, X.card = 1 := by
      intro X hX
      obtain ⟨y,_,rfl⟩ := mem_image.mp (hv.2.1 hX)
      exact card_singleton _
    rw [Register.size,sum_congr rfl h1,sum_const,smul_eq_mul,mul_one]
  have hc := card_sdiff_add_card_eq_card hv.1
  have hs : size (D \ V) + size V = size D := sum_sdiff hv.1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
