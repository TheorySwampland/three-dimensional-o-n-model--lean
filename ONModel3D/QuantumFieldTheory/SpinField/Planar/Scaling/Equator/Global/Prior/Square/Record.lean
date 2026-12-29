module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Register
import Mathlib.Tactic.Linarith

/-! # Two separate records after a prior record

Average the comparison of two records over the outcomes of everything
read before. The four Shannon entropies combine to the conditional
information of the two records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Pinned

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool)) {U Z E D A : Finset ι}

private theorem average_union (f : ProbabilityMeasure (ι → Bool) → ℝ) (h : Disjoint Z D) :
    ∑ q : Pattern (Z ∪ D), weight ν q * f (PinnedLaw ν q) =
      ∑ p : Pattern Z, weight ν p * ∑ d : Pattern D, weight (PinnedLaw ν p) d *
        f (PinnedLaw (PinnedLaw ν p) d) := by
  rw [← (split h rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [weight_split, pinned_pinned ν h rfl, Finset.mul_sum, mul_assoc]

/-- The gain of a record grows by at most its classical information
with a second record when that second record is forgotten. -/
theorem exchange (he : E ⊆ U \ Z) (hd : D ⊆ U \ (Z ∪ E)) (ha : A ⊆ U \ (Z ∪ E ∪ D)) :
    profile ν U Z A - profile ν U (Z ∪ E) A ≤
      shannon ν (Z ∪ E) + shannon ν (Z ∪ D) - shannon ν (Z ∪ E ∪ D) - shannon ν Z +
        (profile ν U (Z ∪ D) A - profile ν U (Z ∪ D ∪ E) A) := by
  have hze : Disjoint Z E := (Finset.subset_sdiff.mp he).2.symm
  have hzed : Disjoint (Z ∪ E) D := (Finset.subset_sdiff.mp hd).2.symm
  have hzd : Disjoint Z D := hzed.mono_left Finset.subset_union_left
  have hd' : D ⊆ (U \ Z) \ E := by rwa [Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib]
  have ha' : A ⊆ (U \ Z) \ (E ∪ D) := by
    rwa [Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib, ← Finset.union_assoc]
  have h₁ : A ⊆ U \ (Z ∪ E) := ha.trans
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl U) Finset.subset_union_left)
  have h₂ : E ⊆ U \ (Z ∪ D) := by
    have := (Finset.subset_sdiff.mp he).1
    grind [Finset.disjoint_left]
  have h₃ : A ⊆ U \ (Z ∪ D ∪ E) := by grind
  rw [profile_drop ν he h₁, profile_drop ν h₂ h₃, shannon_split ν hzd rfl,
    shannon_split ν hzed rfl,
    average_union ν (fun q => gain q (U \ (Z ∪ D)) E A) hzd,
    average_union ν (fun q => shannon q D) hze]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (p : Pattern Z) _ =>
    mul_le_mul_of_nonneg_left (gain_exchange (PinnedLaw ν p) he hd' ha') (weight_nonneg ν p)
  have hu : (U \ Z) \ D = U \ (Z ∪ D) := by
    rw [Finset.sdiff_sdiff_left', Finset.sdiff_union_distrib]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hu] at hs
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
