module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order
import Mathlib.Tactic.Ring

/-! A single bound for the number of endpoint items and a single signed
time window cover both the ordinary bridge and its unmarked pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Meet Real
open Meet.Weight (actual threshold)
open Actual.Ancestor.Shift.Scale (Bounded Rapid)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}
open Network
open Network.Flow (Frame Fit)

variable {κ : Type} {F : Frame κ}

theorem length_bound (F : Frame κ) :
    ∃ L : ℕ, ∀ i j : Fin F.ends.count, ∀ n, (F.bridge i j n).1 ≤ L := by
  let c := fun q : Fin F.ends.count × Fin F.ends.count =>
    1 + (F.ends.outer q.1).size + (F.ends.inner q.2).size
  refine ⟨univ.sup c,fun i j n => le_trans ?_ (le_sup (f := c) (mem_univ (i,j)))⟩
  cases n with
  | zero =>
    change (F.ends.outer i).size + (F.ends.inner j).size ≤
      1 + (F.ends.outer i).size + (F.ends.inner j).size
    omega
  | succ n => exact F.size_bridge i j n

def tick (F : Frame κ) (l : ℕ) (v : Flow.Family) : ℤ :=
  Flow.period F.ratio.val F.period v - (((l+1)*F.long:ℕ):ℤ)

theorem schedule (hf : Fit F) (hw : PositiveScale g w) (b : ℕ) :
    ∃ H : ℕ → ℕ, ShortRange g w H ∧ ∀ s l, l < 2 * depth w b s →
      ∀ i j : Fin F.ends.count, ∀ n : ℕ, n = 0 ∨ n = l+1 →
        (tick F l (F.bridge i j n)).natAbs ≤ H s := by
  obtain ⟨C,h⟩ := lag_bound hf
  refine ⟨_,short_range hw b (2*F.long) C,fun s l hl i j n hn => ?_⟩
  rcases hn with h₀|h₁
  · subst n
    have he : tick F l (F.bridge i j 0) = -gramLag F i j l := by
      rw [gramLag,neg_sub]; rfl
    rw [he,Int.natAbs_neg]
    refine (h i j l).2.2.trans (Nat.add_le_add_right ?_ _)
    rw [← Nat.mul_assoc,Nat.mul_comm (depth w b s) 2]
    exact Nat.mul_le_mul_right _ hl
  subst n
  have he : tick F l (F.bridge i j (l+1)) = -bridgeLag F i j l := by
    rw [bridgeLag,neg_sub]; rfl
  rw [he,Int.natAbs_neg]
  exact (h i j l).1.trans (Nat.le_add_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
