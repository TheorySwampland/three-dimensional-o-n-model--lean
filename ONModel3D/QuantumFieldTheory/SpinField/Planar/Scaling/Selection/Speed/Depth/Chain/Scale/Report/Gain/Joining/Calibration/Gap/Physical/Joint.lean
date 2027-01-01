module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Root

/-! Read a second layout through the root of the first. On point
inputs the full identity is exactly the identification of the two
sets of marked nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical

open Network Network.Flow Finset Function
open Slot (Mass point)
open Letter.Period.Magnetic
open Report (tile center zone vacuum)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m n k : ℕ} {u t : ℝ} {η : Wide}
    {hA : 1 ≤ F.protect} {hu : u < 1/2} {L : Mass F u →L[ℝ] ℝ}
    {J : Type}

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

def located (P : Placement.Layout F u u n) (i : Fin n) := act (P.center i,P.scale i)

set_option maxHeartbeats 500000 in
theorem located_iff (P : Placement.Layout F u u n) (x : Fin n → W) (z : Item) :
    z ∈ nodes (P.assemble x).val ↔ ∃ i, z ∈ (nodes (x i).val).image (located P i) := by
  change z ∈ nodes (Placement.stack _) ↔ _
  rw [stack_mem]
  exact exists_congr fun i => by
    change z ∈ nodes (Placement.place (P.center i) (P.scale i) (x i).val) ↔ _
    rw [show nodes (Placement.place (P.center i) (P.scale i) (x i).val) =
      (nodes (x i).val).image (located P i) from Initial.Place.nodes (P.center i,P.scale i) (x i).val]

variable (P : Placement.Layout F u u n) (H : Placement.Layout F u u k)
    (e : Fin n ≃ J ⊕ Unit) (f : J → ↥(zone m t)) (g : Fin k → ↥(zone m t))

structure Located : Prop where
  outer : ∀ i, located P (e.symm (.inl i)) = act (Report.center (f i).val,tile F m 0)
  inner : ∀ i, located P (e.symm (.inr ())) ∘ located H i =
    act (Report.center (g i).val,tile F m 0)

def joint (x : J ⊕ Fin k → W) : W :=
  P.assemble (Array.assemble e (x ∘ Sum.inl) (H.assemble (x ∘ Sum.inr)))

set_option maxHeartbeats 600000 in
theorem joint_nodes (h : Located P H e f g) (x : J ⊕ Fin k → W) (z : Item) :
    z ∈ nodes (joint P H e x).val ↔ ∃ j,
      z ∈ (nodes (x j).val).image (act (Report.center (Sum.elim f g j).val,tile F m 0)) := by
  rw [joint,located_iff]
  have he : ∀ i, z ∈ (nodes (Array.assemble e (x ∘ Sum.inl)
      (H.assemble (x ∘ Sum.inr)) (e.symm (.inl i))).val).image (located P (e.symm (.inl i))) ↔
      z ∈ (nodes (x (.inl i)).val).image (act (Report.center (f i).val,tile F m 0)) := by
    intro i
    simp only [Array.assemble,e.apply_symm_apply,Sum.elim_inl,comp_apply,h.outer]
  have hi : z ∈ (nodes (Array.assemble e (x ∘ Sum.inl)
      (H.assemble (x ∘ Sum.inr)) (e.symm (.inr ()))).val).image (located P (e.symm (.inr ()))) ↔
      ∃ i, z ∈ (nodes (x (.inr i)).val).image (act (Report.center (g i).val,tile F m 0)) := by
    simp only [Array.assemble,e.apply_symm_apply,Sum.elim_inr,mem_image,located_iff,comp_apply]
    constructor
    · rintro ⟨v,⟨i,w,hw,rfl⟩,rfl⟩
      exact ⟨i,w,hw,(congrFun (h.inner i) w).symm⟩
    rintro ⟨i,w,hw,rfl⟩
    exact ⟨_,⟨i,w,hw,rfl⟩,congrFun (h.inner i) w⟩
  constructor
  · rintro ⟨i,hf⟩
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    cases j with
    | inl j => exact ⟨.inl j,(he j).mp hf⟩
    | inr j =>
      cases j
      obtain ⟨i,hi⟩ := hi.mp hf
      exact ⟨.inr i,hi⟩
  rintro ⟨i|i,hf⟩
  · exact ⟨_,(he i).mpr hf⟩
  exact ⟨_,hi.mpr ⟨i,hf⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical
end
