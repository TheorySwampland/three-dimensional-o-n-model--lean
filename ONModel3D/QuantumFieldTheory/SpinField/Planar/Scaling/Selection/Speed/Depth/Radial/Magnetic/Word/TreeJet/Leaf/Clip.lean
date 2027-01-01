module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove an exceptional forecast as a whole, so the discarded product can be estimated under its original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

def clip (k : ℕ) (r C₀ δ : ℝ) (v : Direction) :=
  if |coeff 0 v| ≤ C₀ ∧ testNorm k r (v - C (coeff 0 v)) ≤ δ then v else 0

theorem zero (h : 0 ≤ C₀) : |coeff 0 (clip k r C₀ δ v)| ≤ C₀ := by
  unfold clip
  split
  · exact ‹_ ∧ _›.1
  simpa only [map_zero,abs_zero] using h

theorem higher (hd : 0 ≤ δ) :
    testNorm k r (clip k r C₀ δ v - C (coeff 0 (clip k r C₀ δ v))) ≤ δ := by
  unfold clip
  split
  · exact ‹_ ∧ _›.2
  simpa only [map_zero,sub_zero] using hd

theorem unchanged (hr : 0 ≤ r) (hu : r ≤ 1)
    (hc : |coeff 0 v| ≤ C₀) (hv : r * testNorm k 1 v ≤ δ) :
    clip k r C₀ δ v = v :=
  ite_eq_left ⟨hc,(test_positive hr hu _ _).trans hv⟩

theorem either : clip k r C₀ δ v = v ∨ clip k r C₀ δ v = 0 := by
  unfold clip
  split <;> simp

theorem positive_tail (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ)
    (ht : ¬testNorm k r (v - C (coeff 0 v)) ≤ δ) (d : ℕ) :
    1 ≤ (r/δ)^d * testNorm k 1 v ^ d := by
  rw [← mul_pow]
  refine one_le_pow₀ ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,one_mul]
  exact (not_le.mp ht).le.trans (test_positive hr hu k v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
