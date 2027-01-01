module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Shape
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity

/-! Exact additivity when the previous part of a sweep has been
incorporated into the conditioning region. The seams of the two
radial cuts are removed by the circular covering property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Set Metric
open Refined.Piece (charge Edge edge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {s w t a r R : ℝ} {p c z y : ℂ} {N S T : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

namespace Shape

variable (h : Shape K s N S T)
include h

theorem empty (w : Seamless M) (hx : ‖x‖ = 1) (he : S = ∅) : charge M x N S T = 0 := by
  subst S
  exact (h.row 0 (by simp)).empty w hx

variable [TopologicalSpace.SeparableSpace H]

theorem split (w : Seamless M) (hx : ‖x‖ = 1) (hs : 0 < s) (ha : 0 < a)
    (hr : a ≤ r) (hi : (c,a) ∈ K) (hj : (c,r) ∈ K) :
    charge M x N (S ∩ ball c r) T = charge M x N (S ∩ ball c a) T +
      charge M x (Packet.base N S c a) (S ∩ layer c a r) T := by
  have k := h.cut hi
  have l := h.next hs hi hj
  have he : M (S ∩ ball c r) = join (M (S ∩ ball c a)) (M (S ∩ layer c a r)) := by
    rw [← Piece.union w k.first l.first k.bound₁ l.bound₁]
    refine ((Cell.disk w c ha).remove (h.cut hj).first (h.cut hj).bound₁).trans (congrArg M ?_)
    rw [frontier,(show IsOpen (ball c a) from isOpen_ball).interior_eq]
    refine Set.ext fun z => ?_
    have ht : z ∈ ball c a → z ∈ ball c r := fun hz => ball_subset_ball hr hz
    simp only [layer,mem_sdiff,mem_inter_iff,mem_union]
    tauto
  obtain ⟨hn,hk⟩ := disjoint_union_left.mp l.disjoint₁
  rw [charge,charge,charge,he,Packet.base,Piece.union w h.base k.first h.bound₀ k.bound₁]
  exact (w.planar.matrix _ h.base h.bound₀).arm_split hx (w.planar.matrix _ h.last h.bound₂)
    (w.planar.matrix _ k.first k.bound₁) (w.planar.matrix _ l.first l.bound₁)
    (w.planar.locality h.disjoint₂) (w.planar.locality k.disjoint₁) (w.planar.locality hn)
    (w.planar.locality (k.disjoint hs).symm) (w.planar.locality (l.disjoint hs).symm)
    (w.planar.locality hk)

theorem extend (w : Seamless M) (hx : ‖x‖ = 1) (hs : 0 < s)
    (ha : 0 < a) (hr : a ≤ r) (c : ℂ) :
    charge M x N (S ∩ ball c r) T = charge M x N (S ∩ ball c a) T +
      charge M x (Packet.base N S c a) (S ∩ layer c a r) T := by
  classical
  let L := insert (c,r) (insert (c,a) K)
  have hh : Shape L s N S T := h.mono
    ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  exact hh.split w hx hs ha hr (by simp [L]) (by simp [L])

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end
