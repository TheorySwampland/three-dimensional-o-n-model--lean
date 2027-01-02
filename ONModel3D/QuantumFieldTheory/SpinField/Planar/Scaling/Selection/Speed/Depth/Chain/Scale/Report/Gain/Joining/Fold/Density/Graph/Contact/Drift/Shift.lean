module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Drift.Interval
import Mathlib.Tactic.Abel

/-! The subtraction is read from the old unit towards the smaller one. The same lower cutoff is used on both sides of the finite rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open WordJet
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

variable (f : Sphere → ℕ → J) (a : Sphere → J) (g : Sphere)

def value (n : ℕ) : J := a g + ∑ j ∈ range n, f g j

def gap (m n : ℕ) : J :=
  value f a g n - value f a (earlier F g m) (n-m)

def cut (m n : ℕ) : J := gap F f a g m (n+m)

omit [Algebra ℝ J] in
theorem rectangle (k m H : ℕ) :
    ∑ i ∈ range k, gap F f a (earlier F g i) m (H-i) =
      ∑ j ∈ range m, gap F f a (earlier F g j) k (H-j) := by
  simpa only [gap,earlier_add,Nat.sub_sub] using
    swap (fun i => value f a (earlier F g i) (H-i)) k m

omit [Algebra ℝ J] in
theorem extend (m h l : ℕ) (hm : m ≤ h) :
    gap F f a g m (h+l) - gap F f a g m h =
      ∑ j ∈ range l, (f g (h+j) - f (earlier F g m) (h+j-m)) := by
  have he : h+l-m = h-m+l := by omega
  simp only [gap,value,he,show ∀ j, h+j-m = h-m+j by intro j; omega]
  rw [sum_range_add,sum_range_add,sum_sub_distrib]
  abel

theorem price {k m h H B : ℕ} {ε : ℝ} (f : Sphere → ℕ → Direction) (a : Sphere → Direction)
    (he : 0 ≤ ε) (hm : m ≤ h) (hh : h ≤ H) (hb : H ≤ h+B)
    (hs : ∀ j, h ≤ j → j < H →
      testNorm k 1 (f g j - f (earlier F g m) (j-m)) ≤ ε) :
    testNorm k 1 (gap F f a g m H - gap F f a g m h) ≤ B*ε := by
  have hx := extend F f a g m h (H-h) hm
  rw [Nat.add_sub_of_le hh] at hx
  rw [hx]
  refine (map_sum_le_sum ..).trans ((sum_le_sum (fun j hj =>
    hs (h+j) (Nat.le_add_right h j) (by have := mem_range.mp hj; omega))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift
end
