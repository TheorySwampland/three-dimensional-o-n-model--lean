module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Restriction

/-! Read a missing-letter probability from the posterior of its reciprocal channel weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}
open Meet.Reading.Orbit (source step constant)

variable {b : ℕ} {K : Channel b A}

theorem restrict_expand (S : Finset Site) (x : ↥S → A) (a : (↥S → A) → ℝ) :
    restrict q S x ((Hilbert.tests q).expand S a) = a x • (Hilbert.tests q).word S x := by
  have hu (y : ↥S → A) : project (Subset.refl S) y = y := rfl
  rw [Tests.expand,map_sum,sum_eq_single_of_mem x (mem_univ _),map_smul]
  · change a x • cut S x ((Hilbert.tests q).word S x) = _
    rw [cut_word (Subset.refl _),hu,ite_eq_left rfl]
  intro y _ hy
  rw [map_smul]
  change a y • cut S x ((Hilbert.tests q).word S y) = _
  rw [cut_word (Subset.refl _),hu,ite_eq_right hy,smul_zero]

/-- Reciprocal probability of the prescribed report, as a finite input test. -/
def reciprocal (K : Channel b A) (q : Letters A) (S : Finset Site) (x : ↥S → A) :=
  (Hilbert.tests q).expand (K.support S) fun y => ((K.block S y).mass x)⁻¹

theorem cancel (K : Channel b A) (q : Letters A) (S : Finset Site) (x : ↥S → A) :
    (indicator q).pull K S x (reciprocal K q S x) = (Hilbert.tests q).one := by
  simp only [Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (partition (K.support S) (Hilbert.tests q).one)
  change (K.block S y).mass x • restrict q (K.support S) y (reciprocal K q S x) = _
  rw [reciprocal,restrict_expand,smul_smul,mul_inv_cancel₀ ((K.block S y).positive x).ne',
    one_smul,cut_one]

variable [Nonempty A] (hk : K.push q = q)

theorem conditional (h : i ∉ S) (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    entries q S y * (source hk).average S y ((Hilbert.tests q).word {i} x) =
      entries q (insert i S) (adjoin i S x y) := by
  rw [← inner_average hk,← cut_law hk,← cut_one {i} x,← insert_cut h,cut_one,Sample.law_word]

theorem conditional_bound (S T : Finset Site) (x : ↥S → A) (y : ↥T → A) :
    |(source hk).average T y ((Hilbert.tests q).word S x)| ≤ 1 := by
  have hp := (source hk).positive T y
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,← abs_of_pos hp,← abs_mul,(source hk).average_word,
    MeasureTheory.measureReal_restrict_apply (measurable_event T y),
    abs_of_nonneg MeasureTheory.measureReal_nonneg,abs_of_pos hp]
  exact MeasureTheory.measureReal_mono Set.inter_subset_left

/-- On the chosen letter, its conditional probability is the inverse
of the actual posterior of a fixed local test. -/
theorem inverse (h : i ∉ S) (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    (source hk).average S y ((Hilbert.tests q).word {i} x) *
      (source hk).average (insert i S) (adjoin i S x y) (step hk (reciprocal K q {i} x)) = 1 := by
  apply mul_left_cancel₀ ((source hk).positive S y).ne'
  rw [← mul_assoc,conditional hk h,← inner_average hk,transfer hk,insert_pull K h,
    cancel,← transfer hk,constant,inner_average hk,Sample.average_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
