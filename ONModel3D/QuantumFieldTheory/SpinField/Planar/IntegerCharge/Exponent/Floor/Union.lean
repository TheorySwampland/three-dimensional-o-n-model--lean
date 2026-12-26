module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup

/-! Every pair of intersecting bridge words contributes to the hit
product at each shared vertex. One such vertex suffices to cover
the full weight of the pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian NonGaussian.Bridge
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

private theorem word_bound (u v : List I) (A B : ℝ≥0∞) :
    A * B ≤ (if ∀ x ∈ u, x ∉ v then A * B else 0) +
      ∑ x : I, (if x ∈ u then A else 0) * (if x ∈ v then B else 0) := by
  split
  · exact le_add_of_nonneg_right zero_le
  · rename_i h
    push Not at h
    obtain ⟨x,hx,hy⟩ := h
    rw [zero_add]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x))
    rw [ite_eq_left hx, ite_eq_left hy]

theorem union_bound (g : Bridge.Graph I E) (a b c d : I) :
    ENNReal.ofReal (response g 1 a b) * ENNReal.ofReal (response g 1 c d) ≤
      disjointMass g a b c d + ∑ x : I, hit g a b x * hit g c d x := by
  have hsum : (∑' u : List I, ∑' v : List I, ∑ x : I,
      (if x ∈ u then ordinary g 1 a b u else 0) * (if x ∈ v then ordinary g 1 c d v else 0)) =
      ∑ x : I, hit g a b x * hit g c d x := by
    simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  rw [← ordinary_total g zero_le_one a b, ← ordinary_total g zero_le_one c d,
    ← ENNReal.tsum_mul_right, disjointMass, ← hsum, ← tsum_add]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_le_tsum fun v => word_bound u v _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
