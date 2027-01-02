module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Foreign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft

/-! The outside child keeps the entire remote word. Its protected caps are still disjoint from the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Letter.Period.Magnetic.Insertion.Tree (Branch Template inner outer nodes_inner nodes_outer)
open Letter.Period.Magnetic.Insertion.Tree.Route (sample physical base_eq)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
variable {Ω : Set (Point 2)} {O : Family} (h : Exterior F Ω w O)
    (hc : Cut F.protect F.ratio.val w g n a) (hw : Proper F w)
    (H : Space J →ₗ[J] J) (A : Matrix κ κ J) (y : Point 2)
local notation "V" => Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F
local notation "U" => Template.read L H
local notation "A₁" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count

include h hc

omit [Fintype κ] in
include hf in
theorem Exterior.up (i : A₁) : Exterior F Ω (Chain.up F w g i) O := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  intro j l
  unfold Chain.up join at j ⊢
  cases j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    obtain ⟨k,_,_,hk,_⟩ := hc.right j
    rw [Apart,hk.same]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hk.last hf.pos.le) le_rfl)
      (h.2.2.1 k l)
  | right j =>
    simp only [Fin.append_right]
    refine (Room.inner_small hf g i j).apart ?_
    obtain ⟨he',_,hl,_⟩ := hc.mark.bounds hc.ratio
    have hh := h.2.2.1 a l
    rw [Apart,he',radius_flip] at hh
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hl hf.pos.le) le_rfl) hh

theorem Exterior.descend (i : A₁) :
    V (down F (join w O) g i) = V (down F w g i) :=
  Chain.same b L H D y A (F := F) (h.down_nodes hc i)

include hf in
theorem Exterior.ascend (i : A₁) :
    V (Chain.up F (join w O) g i) = V (Chain.up F w g i) * Branch.leaf (word J O) := by
  rw [Chain.same b L H D y A (F := F) (h.up_nodes hc i)]
  exact (h.up hf hc i).branch b L D hf H A y

omit hc in
include hf in
theorem Exterior.edge :
    (U).edge (V (join w O)) g = ((U).adjoining (word J O)).edge (V w) g := by
  rw [h.branch b L D hf H A y,(U).edge_mul]
  have hz (R : Letter.Period.Magnetic.Insertion.Tree.Reading (Space J) J) :
      R.edge (Branch.leaf (word J O)) g = 0 := by
    change R.variation 0 + R.value 0 = 0
    rw [map_zero,map_zero,zero_add]
  rw [hz,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
