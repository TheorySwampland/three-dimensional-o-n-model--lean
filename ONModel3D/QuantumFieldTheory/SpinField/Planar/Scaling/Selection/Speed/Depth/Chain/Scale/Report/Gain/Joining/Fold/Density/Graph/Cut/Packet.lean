module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Turn

/-! Along a chain the interior is the original prefix. Its exterior
is obtained by traversing precisely the remaining walls in reverse
order. In particular a packet of length zero changes neither side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet
open Cut.Wall (packet)
open scoped Classical

variable {α β κ : Type} [Fintype κ] (u v : Slot α β → Direction)

def exterior (W : ℕ → Wall α β κ) : ℕ → ℕ → Program α β → Program α β
  | 0, _, A => A
  | n+1, l, A => if l ≤ n then exterior W n l ((turn (W n)).erase A) else A

theorem exterior_top (W : ℕ → Wall α β κ) (n : ℕ) (A : Program α β) :
    exterior W n n A = A := by
  cases n with
  | zero => rfl
  | succ n => rw [exterior,ite_eq_right (Nat.not_succ_le_self _)]

theorem exterior_step (W : ℕ → Wall α β κ) (n l : ℕ) (A : Program α β) (hl : l ≤ n) :
    exterior W (n+1) l A = exterior W n l ((turn (W n)).erase A) := by
  rw [exterior,ite_eq_left hl]

theorem closed_packet (W : ℕ → Wall α β κ) (n : ℕ)
    (h : ∀ l < n, Plain (W l)) (A P : Program α β) :
    closed u v (packet W P n) A = closed u v P (exterior W n 0 A) +
      ∑ l ∈ range n, edge u v (W l) (exterior W n (l+1) A) (packet W P l) := by
  induction n generalizing A with
  | zero => rw [packet,exterior,sum_range_zero,add_zero]
  | succ n ih =>
    rw [packet,cross u v (h n (Nat.lt_succ_self n)),
      ih (fun l hl => h l (Nat.lt_succ_of_lt hl)),sum_range_succ,
      ← add_assoc,exterior_top,exterior_step _ _ _ _ (Nat.zero_le _)]
    refine congrArg (· + _) (congrArg (_ + ·) (sum_congr rfl fun l hl => ?_))
    rw [exterior_step W n (l+1) A (mem_range.mp hl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
