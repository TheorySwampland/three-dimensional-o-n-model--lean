module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Free

/-! Factor the product of charged norms, omitting every letter preserved as a joint test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset
open Roster (Words)
open scoped Classical

variable {ι C : Type} {X T R : Finset Site} (h : Division X T R)
    (E : Finset (Finset Site))
set_option maxHeartbeats 700000
variable [Fintype ι] [DecidableEq ι] (G : Finset ι)

theorem Division.charged_product (f : Slots ι E X → ℝ) :
    (∏ i ∈ h.charged E G, f i) =
      ((∏ i ∈ Gᶜ, f (.inl i)) * ∏ i : Fin E.card, f (.inr (.inl i))) *
        ∏ i : ↥T, f (h.fixedIndex E ι i) := by
  have d₁ : Disjoint ((Gᶜ).image Sum.inl) (groups ι E X) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp hi
    simp [groups] at hj
  have d₂ : Disjoint ((Gᶜ).image Sum.inl ∪ groups ι E X)
      (univ.image (h.fixedIndex E ι)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp hj
    simp [groups,fixedIndex] at hi
  rw [charged,prod_union d₂,prod_union d₁,prod_image Sum.inl_injective.injOn,
    prod_image (h.fixed_injective E).injOn,groups,prod_image]
  exact fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj e)

open Network Network.Flow Acceleration
open Slot (Mass)
open Support (Space)
open Cluster (site)
variable {κ : Type} {F : Frame κ} {u v r H : ℝ} {D : ι → Route} {E : Finset (Finset Site)}
    (he : Register.Packet H E) (x : Input F u v r D) (a : ∀ i, Space F v r (site he i))
    (c : Words (Mass F u) T) (e : Words (Mass F u) R)

theorem Division.load_norm :
    (∏ i ∈ h.charged E G, ‖load he x a (h.merge c e) i‖) =
      ((∏ i ∈ Gᶜ, ‖x i‖) * ∏ i, ‖a i‖) * ∏ i, ‖c i‖ := by
  rw [h.charged_product]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun i _ => ?_)
  change ‖h.merge c e ⟨i.val,h.left i.property⟩‖ = _
  rw [h.merge_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
