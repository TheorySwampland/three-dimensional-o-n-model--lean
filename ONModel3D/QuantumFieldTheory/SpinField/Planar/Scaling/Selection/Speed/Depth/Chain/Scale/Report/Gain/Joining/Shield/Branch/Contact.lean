module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Root

/-! Count all possible attachment anchors in a grid at the current
scale. The same spacing estimate applies to the current roots and
to the neighbors exposed by a single attachment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

structure Mesh (X : Type) where
  cells : Finset X
  center : X → Space
  unit : ℝ
  radius : ℝ
  positive : 0 < unit
  nonneg : 0 ≤ radius
  spaced : ∀ i ∈ cells, ∀ j ∈ cells, dist (center i) (center j) ≤ 2*unit → i = j

namespace Mesh

variable {X I : Type} (G : Mesh X)

def ball (z : Space) := G.cells.filter fun i => dist z (G.center i) ≤ G.radius

def around (P : Finset X) := P.biUnion fun i => G.ball (G.center i)

def hits (S : Finset I) (U : I → Finset X) (P : Finset X) :=
  S.filter fun i => ∃ x ∈ G.around P, x ∈ U i

def neighbors (S : Finset I) (U : I → Finset X) (i : I) := G.hits S U (U i)

variable {L : ℕ}

def Capacity (L : ℕ) := (2*(1+G.radius/G.unit))^3 ≤ (L:ℝ)

theorem ball_bound (h : G.Capacity L) (z : Space) : (G.ball z).card ≤ L := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Lattice.packing (G.ball z) G.center G.nonneg G.positive
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi _ hj =>
      G.spaced _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1)).trans h

theorem area (h : G.Capacity L) (P : Finset X) : (G.around P).card ≤ L * P.card := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ => L) (fun _ _ => G.ball_bound h _)).trans_eq ?_
  rw [sum_const,smul_eq_mul,mul_comm]

def anchored {S : Finset I} {U : I → Finset X} {w : I → ℝ} {m : I → ℕ} {v : ℝ}
    (R : Register X) {n j : ℕ} (hj : j < n)
    (h : G.Capacity L) (hv : 0 ≤ v) (hl : L*v ≤ 1)
    (hm : ∀ i ∈ S, (U i).card ≤ m i)
    (hb : ∀ x, ∑ i ∈ S with x ∈ U i, w i * Real.exp (2*(m i:ℝ)) ≤ v) :
    Anchored S (G.hits S U (R.current j)) (G.neighbors S U) w m v
      ((L*v)*(R.count n j:ℝ)) where
  X := X
  sites := U
  contact i := G.around (U i)
  start := G.around (R.current j)
  roots _ hi := (mem_filter.mp (mem_inter.mp hi).2).2
  next _ _ _ hj := (mem_filter.mp hj).2
  inside _ _ := filter_subset _ _
  budget := hb
  capacity i hi := by
    have h₁ := (G.area h (U i)).trans (Nat.mul_le_mul_left L (hm i hi))
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁ : (_:ℝ) ≤ _) hv
    rw [Nat.cast_mul,mul_right_comm] at h₂
    exact h₂.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hl)
  initial := by
    have h₁ := (G.area h (R.current j)).trans (Nat.mul_le_mul_left L (R.current_bound hj))
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁ : (_:ℝ) ≤ _) hv
    rw [Nat.cast_mul,mul_right_comm] at h₂
    exact h₂

end Mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
