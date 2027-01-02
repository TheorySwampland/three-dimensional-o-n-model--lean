module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Part

/-! Track the actual nodes of a cut after adjoining a separate observation. The inside is unchanged, and all exterior insertions stay on the outside. -/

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

omit [Fintype κ]

include h hc

theorem Exterior.cut :
    Cut F.protect F.ratio.val (join w O) g n (Fin.castAdd O.1 a) := by
  refine ⟨hc.ratio,hc.legal.join h.2.1.legal (fun i j => Or.inl (h.2.2.1 i j)),?_⟩
  simpa only [join,Fin.append_left] using hc.mark

theorem Exterior.outside {x : Item} (hx : x ∈ nodes O) :
    x ≠ w.2 a ∧ ¬Within F.protect F.ratio.val x (w.2 a) := by
  obtain ⟨j,rfl⟩ := mem_nodes.mp hx
  have hj := h.2.2.1 a j
  constructor
  · intro he'
    rw [he'] at hj
    exact Mark.Tree.free_irrefl hc.ratio.one hc.ratio.large.le _ (Or.inl hj)
  rw [Apart,add_comm,radius_flip] at hj
  exact Room.apart_excludes hc.ratio hj

theorem Exterior.inside_nodes :
    inner F.protect F.ratio.val (join w O) (Fin.castAdd O.1 a) =
      inner F.protect F.ratio.val w a := by
  simp only [Letter.Period.Magnetic.Insertion.Tree.inner,nodes_join,filter_union]
  simp only [join,Fin.append_left]
  have hx : (nodes O).filter (fun i => Within F.protect F.ratio.val i (w.2 a)) = ∅ := by
    refine filter_eq_empty_iff.mpr fun i hi => (h.outside hc hi).2
  rw [hx,union_empty]

theorem Exterior.outside_nodes :
    outer F.protect F.ratio.val (join w O) (Fin.castAdd O.1 a) =
      outer F.protect F.ratio.val w a ∪ nodes O := by
  simp only [outer,nodes_join,filter_union]
  simp only [join,Fin.append_left]
  rw [filter_true_of_mem (s := nodes O) (fun _ hi => h.outside hc hi)]

theorem Exterior.down_nodes (i : A₁) :
    nodes (down F (join w O) g i) = nodes (down F w g i) := by
  rw [down,down,nodes_join,nodes_join,nodes_inner (h.cut hc),nodes_inner hc,h.inside_nodes hc]
  simp only [join,Fin.append_left]

theorem Exterior.up_nodes (i : A₁) :
    nodes (up F (join w O) g i) = nodes (join (up F w g i) O) := by
  rw [up,up,nodes_join,nodes_join,nodes_join,nodes_outer (h.cut hc),nodes_outer hc,
    h.outside_nodes hc]
  simp only [join,Fin.append_left]
  rw [union_right_comm _ (nodes O),union_right_comm _ (nodes O)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
