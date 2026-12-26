module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Cells
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Norm
import Mathlib.Tactic

/-! The distance reserved on both sides of a moving observation becomes a pair of powers of D. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable [Fintype P] [DecidableEq P]

theorem insertions (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (rev : Bool) (b : ZMod L.val) {m p : ℕ} (hp : 0 < p)
    (s : Fin m → Site L) (k q j : Fin m → ℕ) (f : Fin m → Spin N → ℝ)
    (hlen : ∑ i, span p (k i) (q i) = L.val)
    (hpos : ∀ i, level rev (s i) = b + ↑(∑ l ∈ Finset.Iio i, span p (k l) (q l)) + ↑(2*p))
    (hj : ∀ i, j i ≤ k i) :
    total β x w (fun σ => ∏ i, f i (σ (hop rev (s i) (j i)))) =
      (List.ofFn fun i => D L β x w ^ (p + j i) * insert x (f i) (offset (s i) p) *
        D L β x w ^ (p + (k i - j i)) * (shift P (L := L) 1 ^ (2*p + k i) * Q L β x w ^ q i)).prod.trace := by
  have hn (i : Fin m) : 2*(p+j i) + (2*(p+(k i - j i)) + q i) = span p (k i) (q i) := by
    unfold span
    have := hj i
    omega
  have hh (i : Fin m) : level rev (hop rev (s i) (j i)) =
      b + ↑((∑ l ∈ Finset.Iio i, span p (k l) (q l)) + 2*(p+j i)) := by
    rw [level_hop, hpos]
    push_cast
    ring
  have h := sites L β x w rev b (fun i => hop rev (s i) (j i)) (fun i => 2*(p+j i))
    (fun i => 2*(p+(k i - j i)) + q i) (fun i => span p (k i) (q i))
    f (fun _ => by omega) hn hlen hh
  simpa only [segment L β x w _ rev _ p _ (hj _)] using h

theorem insertions_tail (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (rev : Bool) (b : ZMod L.val) {m p : ℕ} (hp : 0 < p)
    (s : Fin m → Site L) (k q j : Fin m → ℕ) (f : Fin m → Spin N → ℝ)
    (hlen : ∑ i, span p (k i) (q i) = L.val)
    (hpos : ∀ i, level rev (s i) = b + ↑(∑ l ∈ Finset.Iio i, span p (k l) (q l)) + ↑(2*p))
    (hj : ∀ i, j i ≤ k i) (hq : ∀ i, 2*p ≤ q i) :
    total β x w (fun σ => ∏ i, f i (σ (hop rev (s i) (j i)))) =
      (List.ofFn fun i => D L β x w ^ (p + j i) * insert x (f i) (offset (s i) p) *
        D L β x w ^ (p + (k i - j i)) * (shift P (L := L) 1 ^ (3*p + k i) *
          Q L β x w ^ (q i - 2*p)) * D L β x w ^ p).prod.trace := by
  rw [insertions L β x w rev b hp s k q j f hlen hpos hj]
  refine congrArg Matrix.trace (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
  rw [reserve L β x w p (k i) (q i) (hq i)]
  simp only [mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
