module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Removal

/-! Read one open chain by its endpoint label. Releasing labels separately
keeps every contribution when several endpoints occupy the same site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory
open Bridge.Occupation (unit)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

private theorem release_sum (F : I → (I → ℕ) → ℝ) (n : I → ℕ) (i : I) :
    (∑ b, Chain.release b (F b) (n + unit i)) =
      (∑ b, Chain.release b (fun m => F b (m + unit i)) n) + F i n := by
  simp only [unit, Chain.release_add, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem release_unit (F : I → (I → ℕ) → ℝ) (i : I) :
    (∑ b, Chain.release b (F b) (unit i)) = F i 0 := by
  simpa [Chain.release] using release_sum F 0 i

theorem read_one (a b : I) (p n : I → ℕ) :
    (∫ s, Sector.residual g (s 0) p n ∂Marked.law g 1 a b) ≤
      Sector.residual g 1 (p + unit a) (n + unit b) := by
  let F (i : I) (m : I → ℕ) := ∫ s, Sector.residual g (s 0) p m ∂Marked.law g 1 a i
  have he : Sector.residual g 1 (p + unit a) (n + unit b) =
      ∑ i, Chain.release i (F i) (n + unit b) :=
    Chain.extract g zero_le_one a p _
  rw [he, release_sum]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => Sector.residual_nonneg ..)

theorem read_three (a b c d : I) (p : I → ℕ) :
    Sector.residual g 1 (p + unit a) (unit b + unit c + unit d) =
      (∫ s, Sector.residual g (s 0) p (unit c + unit d) ∂Marked.law g 1 a b) +
      (∫ s, Sector.residual g (s 0) p (unit b + unit d) ∂Marked.law g 1 a c) +
      (∫ s, Sector.residual g (s 0) p (unit b + unit c) ∂Marked.law g 1 a d) := by
  let F (i : I) (m : I → ℕ) := ∫ s, Sector.residual g (s 0) p m ∂Marked.law g 1 a i
  have he : Sector.residual g 1 (p + unit a) (unit b + unit c + unit d) =
      ∑ i, Chain.release i (F i) (unit b + unit c + unit d) :=
    Chain.extract g zero_le_one a p _
  rw [he, release_sum, release_sum, release_unit, zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
