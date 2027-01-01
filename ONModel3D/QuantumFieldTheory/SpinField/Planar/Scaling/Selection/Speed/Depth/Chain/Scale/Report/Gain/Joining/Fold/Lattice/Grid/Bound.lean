module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Grid.Descent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate a sequence from finitely many samples with an error in its top differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Grid

open Finset Real

variable {f : ℕ → ℝ} {m h n l k N : ℕ} {a b d ε : ℝ}


def cost (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => 2^l + 2*((l:ℝ)+1)*cost l i

theorem cost_pos (l k : ℕ) : 0 < cost l k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [cost]; positivity

theorem descend (hh : 0 < h) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hc : ∀ j ≤ l, |f (j*h)| ≤ d)
    (ht : ∀ j ≤ (l+1)*h, |(fwdDiff 1)^[l+1] f j| ≤ ε)
    (hm : m+k = l+1) (hn : n ≤ (l+1)*h) :
    (h:ℝ)^m * |(fwdDiff 1)^[m] f n| ≤ cost l k * (d+(h:ℝ)^(l+1)*ε) := by
  induction k generalizing n m with
  | zero =>
    simp only [Nat.add_zero] at hm
    rw [hm,cost,one_mul]
    exact (mul_le_mul_of_nonneg_left (ht n hn) (by positivity)).trans (le_add_of_nonneg_left hd)
  | succ k ih =>
    have := cost_pos l k
    refine (step hh hd (a := cost l k * (d+(h:ℝ)^(l+1)*ε)) (by positivity)
      (m := m) (by omega) hc (fun j hj => ih (by omega) hj) hn).trans ?_
    rw [cost,add_mul,mul_assoc (2*((l:ℝ)+1))]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity)) _

theorem centered (l : ℕ) (f : ℕ → ℝ) :
    (fwdDiff 1)^[l+1] (fun j => f j-f 0) = (fwdDiff 1)^[l+1] f := by
  simp only [Function.iterate_succ_apply]
  congr 1
  funext n
  simp only [fwdDiff]
  ring

theorem bound (hh : 0 < h) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hc : ∀ j ≤ l, |f (j*h)-f 0| ≤ d)
    (ht : ∀ j ≤ (l+1)*h, |(fwdDiff 1)^[l+1] f j| ≤ ε)
    (hn : n ≤ h) :
    |f n-f 0| ≤ cost l (l+1) * (d+(h:ℝ)^(l+1)*ε) := by
  have hx := descend (f := fun j => f j-f 0) (m := 0) (k := l+1) hh hd he hc
    (by rw [centered]; exact ht) (zero_add _) (hn.trans (Nat.le_mul_of_pos_left h (by omega)))
  simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Grid
end
