module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.List
import Mathlib.Tactic.Linarith

/-! The actual open observer, common part, and remote addition
of a physical node satisfy the packet hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (Strip Step Panel point angle)
open Refined.Piece (Edge edge)
open Refined.Clearance (Family)
open scoped ComplexConjugate

variable {u p q s w a t b r R : ℝ} {z y : ℂ} {k n j : ℕ}
    {K : Finset (ℂ × ℝ)}

theorem region (h : annulus p q ⊆ K) (hi : (Complex.I,√(2:ℝ)) ∈ K)
    (ha : (direction a,√(2:ℝ)) ∈ K) : Edge K (Fan.region p q a) :=
  (edge (h (show (0,p) ∈ annulus p q by simp [annulus]))).union
    ((edge (h (show (0,q) ∈ annulus p q by simp [annulus]))).inter (sweep hi ha))

local notation "W" => Fan.window k R
local notation "A" => Fan.before p q (angle k n j) (Fan.parent W n j)
local notation "B" => Fan.after p q (angle k n j) (Fan.width k n) (W n j)
local notation "L" => list k n j p q R

theorem boundary : Edge L A ∧ Edge L B := by
  have hi : (Complex.I,√(2:ℝ)) ∈ L := by simp [list,turns]
  have ha : annulus p q ⊆ L := Finset.subset_union_left.trans Finset.subset_union_right
  have ht : (direction (angle k n j),√(2:ℝ)) ∈ L := by simp [list,turns]
  have hu : (direction (angle k n j + Fan.width k n),√(2:ℝ)) ∈ L := by simp [list,turns]
  have hw : (point (angle k n j),R*Fan.width k n) ∈ L := by simp [list,windows]
  exact ⟨(parent Finset.subset_union_left).inter (region ha hi ht),
    (edge hw).inter (region ha hi hu)⟩

theorem shape (h : Panel p q u (angle k n j) (Fan.width k n) (W n j) (Fan.parent W n j))
    (hs : s ≤ Fan.width k n) :
    Packet.Shape L s (A ∩ B) (B \ closure A) (A \ closure B) := by
  have hb := isBounded_ball.subset h.bounded
  obtain ⟨ha,hb'⟩ := boundary (k := k) (n := n) (j := j) (R := R) (p := p) (q := q)
  refine ⟨h.old.1.inter h.new.1,h.new.1.sdiff isClosed_closure,h.old.1.sdiff isClosed_closure,
    hb.subset (inter_subset_left.trans subset_union_left),
    hb.subset (sdiff_subset.trans subset_union_right),hb.subset (sdiff_subset.trans subset_union_left),
    disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.1),
    disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.2),
    ha.inter hb',hb'.inter ha.outside,?_⟩
  intro z hz y hy
  linarith only [h.toCut.gap hz hy,h.toStep.pos,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
