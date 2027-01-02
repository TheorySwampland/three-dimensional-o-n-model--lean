module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Drift.Shift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a common microscopic bottom for the two finite sums. Only the last few unit shells at each endpoint need a comparison with the neighboring reference. -/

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

variable (f : Sphere → ℕ → Direction) (a : Sphere → Direction)
    (g : Sphere) {k h m : ℕ} {ε : ℝ}

def Small (k h m : ℕ) (ε : ℝ) : Prop :=
  (∀ i < F.long, ∀ j, h+m-i ≤ j → j < h+m →
    let q := earlier F g i
    testNorm k 1 (f q j - f (earlier F q m) (j-m)) ≤ ε) ∧
  (∀ i < m, ∀ j, h ≤ j → j < h+m-i →
    let q := earlier F g i
    testNorm k 1 (f q j - f (earlier F q F.long) (j-F.long)) ≤ ε)

def toll (m : ℕ) := (F.long:ℝ)^2 + (m:ℝ)^2

theorem compare (hh : F.long ≤ h) (he : 0 ≤ ε) (hs : Small F f g k h m ε) :
    testNorm k 1 ((∑ i ∈ range F.long, cut F f a (earlier F g i) m h) -
      ∑ i ∈ range m, gap F f a (earlier F g i) F.long h) ≤ toll F m * ε := by
  let x := ∑ i ∈ range F.long, gap F f a (earlier F g i) m (h+m-i)
  let y := ∑ i ∈ range m, gap F f a (earlier F g i) F.long (h+m-i)
  have h₁ : testNorm k 1 ((∑ i ∈ range F.long, cut F f a (earlier F g i) m h) - x) ≤
      (F.long:ℝ)^2*ε := by
    unfold x cut
    rw [← sum_sub_distrib]
    refine (map_sum_le_sum ..).trans ((sum_le_sum fun i hi =>
      price F (earlier F g i) (m := m) (B := F.long) f a he
        (by have := mem_range.mp hi; omega) (Nat.sub_le _ i)
        (by have := mem_range.mp hi; omega) (hs.1 i (mem_range.mp hi))).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  have h₂ : testNorm k 1 (y - ∑ i ∈ range m, gap F f a (earlier F g i) F.long h) ≤
      (m:ℝ)^2*ε := by
    unfold y
    rw [← sum_sub_distrib]
    refine (map_sum_le_sum ..).trans ((sum_le_sum fun i hi =>
      price F (earlier F g i) (B := m) f a he hh
        (by have := mem_range.mp hi; omega) (Nat.sub_le _ i)
        (hs.2 i (mem_range.mp hi))).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  have hr : x = y := rectangle F f a g F.long m (h+m)
  rw [← sub_add_sub_cancel _ x _,toll,add_mul]
  exact (map_add_le_add ..).trans (add_le_add h₁ (hr.symm ▸ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift
end
