module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Vacuum

/-! Unroll the actual vacuum measurement as a product of normal measures evaluated on the same assembled magnetic graph. One choice of the outer scale works for every tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open Network Network.Flow
open Stress.Multiple.Expansion.Window (Block)
open Acceleration.Support (Space Fiber toSlot)
open scoped Classical
variable {κ : Type} {F : Frame κ} {M ℓ : ℕ}
    {θ : Wide} {hA : 1 ≤ F.protect} {o : F.Tables}
    {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}

local notation "r" => Subtype.val (Slot.scale F ℓ)

set_option maxHeartbeats 1200000 in
theorem Direct.point (h : Direct θ hA o ℓ hs M O) :
    ∃ (N : ℕ) (hV : box M ⊆ box N)
      (hd : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val)
      (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p),
      Visit.radius M N < 1/2 ∧ ∀ x : ↥(box M) → Fiber F (r/2) r {0},
        O (fun i => Acceleration.Support.point θ (x i)) =
          Flow.value F.cost F.period_pos o θ.width
            ((Visit.chartLayout ℓ hV hd hp (Visit.border hV)).assemble
              (Acceleration.Support.slot ∘ x ∘ (box M).equivFin.symm)).val := by
  obtain ⟨N,hV,hd,hp,hv,rfl⟩ := h
  let L := Visit.chartLayout ℓ hV hd hp (Visit.border hV)
  refine ⟨N,hV,hd,hp,hv,?_⟩
  intro x
  let R := Letter.Period.Magnetic.Cylinder.read hA hv θ o (F.slice o θ.width)
  change R (L.product θ hA hs (fun j =>
    toSlot r (Acceleration.Support.point θ (x ((box M).equivFin.symm j))))) = _
  have he (j : Fin (box M).card) :
      toSlot r (Acceleration.Support.point θ (x ((box M).equivFin.symm j))) =
      Slot.point θ ((Acceleration.Support.slot ∘ x ∘ (box M).equivFin.symm) j) :=
    Acceleration.Support.origin_point θ _
  rw [funext he,L.product_point]
  dsimp only [R]
  rw [Letter.Period.Magnetic.Cylinder.read_point,F.put_slice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
