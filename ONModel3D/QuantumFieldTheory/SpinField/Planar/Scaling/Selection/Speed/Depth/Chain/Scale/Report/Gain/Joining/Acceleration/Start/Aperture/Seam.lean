module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Attached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Correct

/-! Open one physical seam with a remote tensor in the outer child. The correction and the two root terms use the same functional. -/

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

variable {v : Space J}
local notation "S" => Chain.clamp F (Book.entry D)
local notation "R" => Chain.clamp F A
local notation "B₀" => (fun i => L (Branch.base (V (down F w g i))))
local notation "Z₀" => (fun i => Chain.root b L H D y A (F := F) (down F w g i))
local notation "U₀" => (fun i => attach b L D H A y F (up F w g i))

def outerEdge (H : Space J →ₗ[J] J) (A : Matrix κ κ J)
    (y : Point 2) (F : Network.Flow.Frame κ) (w : Family) (g : Sphere) : Space J →ₗ[J] J :=
  let t := Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F w
  H.comp (LinearMap.mul J _ (t.first g)) + L.comp (LinearMap.mul J _ (t.second g))

def evaluation (H : Space J →ₗ[J] J) (A : Matrix κ κ J)
    (y : Point 2) (F : Network.Flow.Frame κ) (w : Family) : Space J →ₗ[J] J :=
  L.comp (LinearMap.mul J _ (Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F w).base)

local notation "U₁" => (fun i => evaluation b L D H A y F (up F w g i))

def seam (H : Space J →ₗ[J] J) (A : Matrix κ κ J)
    (y : Point 2) (F : Network.Flow.Frame κ) (w : Family) (g : Sphere) : Space J →ₗ[J] J :=
  let u i := L (Letter.Period.Magnetic.Insertion.Tree.Route.sample b L H D A y F (down F w g i)).base
  let z i := Chain.root b L H D y A (F := F) (down F w g i)
  let r i := evaluation b L D H A y F (up F w g i)
  let t i := attach b L D H A y F (up F w g i)
  let c := Chain.clamp F (Book.entry D)
  show Space J →ₗ[J] J from
    -(if hit y g then ∑ p : Fin F.ends.count × Fin F.ends.count, (c p * u p.1) • t p.2
      else ∑ p : Fin F.ends.count × Fin F.ends.count, (c p * z p.1) • r p.2) +
      ∑ p : Fin F.ends.count × Fin F.ends.count, (Chain.clamp F A p * u p.1) • r p.2

theorem outer_edge_eq (v : Space J) :
    outerEdge b L D H A y F w g v = ((U).adjoining v).edge (V w) g := rfl

theorem evaluation_eq (v : Space J) :
    evaluation b L D H A y F w v = L ((V w).base * v) := rfl

theorem seam_eq (v : Space J) :
    seam b L D H A y F w g v =
      -(if hit y g then ∑ p : P, S p * B₀ p.1 * U₀ p.2 v
        else ∑ p : P, S p * Z₀ p.1 * U₁ p.2 v) +
          ∑ p : P, R p * B₀ p.1 * U₁ p.2 v := by
  cases e : hit y g <;> simp only [seam,e,Bool.false_eq_true,ite_false,ite_true,
    LinearMap.add_apply,LinearMap.neg_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

include hf he hc

theorem Exterior.seam (h : Exterior F Ω w O) :
    outerEdge b L D H A y F w g (word J O) =
      seam b L D H A y F w g (word J O) := by
  have hi (i) := h.descend b L D hc H A y i
  have ho (i) := h.ascend b L D hf hc H A y i
  rw [outer_edge_eq,← h.edge b L D hf H A y,Chain.seam_read b L H D y A hf (h.cut hc) he,
    seam_eq]
  simp only [Chain.root,hi,ho,(U).root_mul _ (Branch.leaf_outside _),
    attach_eq,outerRoot,evaluation_eq]
  rfl

theorem seam_of_mem (hv : v ∈ exteriorSpace J F Ω w) :
    outerEdge b L D H A y F w g v = seam b L D H A y F w g v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨O,h,rfl⟩ := hx
    exact h.seam b L D hf he hc H A y
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
