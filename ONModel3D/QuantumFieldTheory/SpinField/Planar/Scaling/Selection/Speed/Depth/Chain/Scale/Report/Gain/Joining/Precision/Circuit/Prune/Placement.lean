module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Pieces

/-! Compute the true original positions of each added component and letter before the next change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B X Y : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000
open Translation.Packet (packets mem_packets)
open Board (available)
open Register (Packet)
open Cluster (site)

variable {D : ι → Route} {E : Finset (Finset Site)}
    (he : Packet H E) {V : Finset Site}
variable [Fintype ι] [DecidableEq ι]
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}

local notation "S₁" => Input F u (r*(1/2+δ)) r (rows D he V)
local notation "S₂" => Sample F u (r*(1/2+δ)) r (rows D he V)
local notation "N₁" => Atom F u (r*(1/2+δ)) r ∘ rows D he V

def actual (x : S₂) :=
  (Raise.occupied g he).assemble (fun i => x (.inr (.inl i)))

def localWord (x : S₂) (i : ↥V) : Slot.Local F u := x (.inr (.inr i))

def ordinary (x : S₂) :=
  (Raise.ordinary g l.small l.lattice V).assemble
    (fun i => Support.single r (localWord he x (V.equivFin.symm i)))

omit [Fintype ι] [DecidableEq ι] in
theorem incoming_at (x : S₂) :
    incoming g η he (insertions η x) = Support.point η (actual g he x) :=
  Support.Layout.product_point ..

omit [Fintype ι] [DecidableEq ι] in
theorem background_at (x : S₂) :
    background g l η he (insertions η x) = Support.point η (ordinary g l he x) := by
  change (Raise.ordinary g l.small l.lattice V).product η g.protect g.small
    (fun i => Support.toSingle r (Slot.point η (localWord he x (V.equivFin.symm i)))) = _
  simp only [Turn.single_point,Support.Layout.product_point]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem actual_spots (x : S₂) :
    nodes (actual g he x).val =
      univ.biUnion (fun i : Fin E.card =>
        spot g (rows D he V (.inr (.inl i))) (x (.inr (.inl i)))) := by
  ext z
  rw [actual]
  erw [Turn.assembled]
  rw [mem_biUnion]
  refine exists_congr fun i => ?_
  change z ∈ (nodes (x (.inr (.inl i)) : Fiber F (v₀) r (site he i)).val).image
    (act (0,⟨1,one_pos⟩)) ↔ _
  rw [Exterior.act_identity]
  exact ⟨fun hm => ⟨mem_univ _,hm⟩,And.right⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ordinary_spots (x : S₂) :
    nodes (ordinary g l he x).val =
      univ.biUnion (fun i : ↥V =>
        spot g (rows D he V (.inr (.inr i))) (x (.inr (.inr i)))) := by
  ext z
  rw [ordinary,Turn.assembled,mem_biUnion]
  let L := Raise.ordinary g l.small l.lattice V
  have h (i : Fin V.card) :
      z ∈ (nodes (Support.single r (localWord he x (V.equivFin.symm i))).val).image
        (act (L.center i,L.scale i)) ↔
      z ∈ spot g (rows D he V (.inr (.inr (V.equivFin.symm i))))
        (x (.inr (.inr (V.equivFin.symm i)))) := by
    change _ ↔ z ∈ (nodes (Placement.place (L.center i) (L.scale i)
      (localWord he x (V.equivFin.symm i)).val)).image id
    rw [image_id,Initial.Place.nodes (L.center i,L.scale i) (localWord he x (V.equivFin.symm i)).val]
    rfl
  simp only [mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨V.equivFin.symm i,(h i).mp hi⟩
  rintro ⟨i,hi⟩
  exact ⟨V.equivFin i,(h (V.equivFin i)).mpr (by rw [V.equivFin.symm_apply_apply]; exact hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
