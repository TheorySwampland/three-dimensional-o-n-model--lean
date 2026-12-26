module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Half
import Mathlib.Tactic

/-! Moving an insertion along a diagonal changes only the two adjacent powers of the positive transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

theorem level_hop (rev : Bool) (s : Site L) (j : ℕ) :
    level rev (hop rev s j) = level rev s + ↑(2*j) := by
  cases rev <;> simp [hop, level] <;> ring

theorem offset_hop (rev : Bool) (s : Site L) (p j : ℕ) :
    offset (hop rev s j) 0 - delta L (↑(p + j)) = offset s p := by
  funext i
  fin_cases i <;> simp [offset, hop, delta]

variable [Fintype P] [DecidableEq P]

theorem shift_insert_hop (x : P → Spin N) (f : Spin N → ℝ) (rev : Bool)
    (s : Site L) (p j : ℕ) :
    shift P (L := L) 1 ^ (p+j) * insert x f (offset (hop rev s j) 0) =
      insert x f (offset s p) * shift P (L := L) 1 ^ (p+j) := by
  rw [shift_pow, shift_insert, offset_hop]

variable (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ)

theorem segment (f : Spin N → ℝ) (rev : Bool) (s : Site L) (p q : ℕ) {j k : ℕ} (hj : j ≤ k) :
    Q L β x w ^ (2*(p+j)) * insert x f (offset (hop rev s j) 0) *
      Q L β x w ^ (2*(p+(k-j)) + q) =
    D L β x w ^ (p+j) * insert x f (offset s p) * D L β x w ^ (p+(k-j)) *
      (shift P (L := L) 1 ^ (2*p+k) * Q L β x w ^ q) := by
  have hc := ((shift_commute_D L β x w 1).pow_left (p+j)).pow_right (p+(k-j))
  rw [Q_even, pow_add _ (2*(p+(k-j))), Q_even, mul_assoc _ _ (insert x f _), shift_insert_hop]
  simp only [mul_assoc]
  rw [← mul_assoc (shift P (L := L) 1 ^ (p+j)) (D L β x w ^ (p+(k-j))), hc.eq,
    mul_assoc (D L β x w ^ (p+(k-j))), ← mul_assoc (shift P (L := L) 1 ^ (p+j)),
    ← pow_add, show (p+j) + (p+(k-j)) = 2*p+k by omega]

theorem reserve (p k q : ℕ) (hq : 2*p ≤ q) :
    shift P (L := L) 1 ^ (2*p+k) * Q L β x w ^ q =
      (shift P (L := L) 1 ^ (3*p+k) * Q L β x w ^ (q - 2*p)) * D L β x w ^ p := by
  have he : Q L β x w ^ q = Q L β x w ^ (q - 2*p) * Q L β x w ^ (2*p) := by
    rw [← pow_add, Nat.sub_add_cancel hq]
  have hc := ((shift_commute_Q L β x w 1).pow_left p).pow_right (q - 2*p)
  have hd := ((shift_commute_D L β x w 1).pow_left p).pow_right p
  rw [he, Q_even, ← hd.eq, ← mul_assoc _ (shift P (L := L) 1 ^ p), ← hc.eq,
    ← mul_assoc, ← mul_assoc, ← pow_add, show 2*p+k+p = 3*p+k by omega]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
