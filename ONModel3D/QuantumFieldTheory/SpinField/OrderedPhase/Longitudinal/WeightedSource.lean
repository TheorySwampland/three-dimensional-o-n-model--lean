module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellSource
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.GreenScale

/-! Finite weighted sources for the boundary layer in longitudinal-zero/proof.md,
line 33. Injective site indexing controls both source norms by the number
of indices where the weights may be nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {I : Type} [Fintype I] {N : ℕ+}

def weightedSource (x : I → Site) (w : I → ℝ) : Infrared.Source 1 :=
  ∑ i, w i • (Finsupp.single (x i) (EuclideanSpace.single 0 1) : Infrared.Source 1)

theorem evaluate_weightedSource (x : I → Site) (w : I → ℝ) (P : Spin N → ℝ)
    (σ : SpinConfiguration N) :
    PolynomialField.evaluate (oneReading P) (weightedSource x w) σ =
      ∑ i, w i * P (σ (x i)) := by
  rw [weightedSource, PolynomialField.evaluate, Infrared.pair_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, Infrared.pair, Finsupp.sum_single_index,
    real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  · simp only [oneReading, EuclideanSpace.single, PiLp.single_eq_same]
  · exact inner_zero_left _

theorem weightedSource_apply {x : I → Site} (hx : Function.Injective x) (w : I → ℝ) (i : I) :
    weightedSource x w (x i) = w i • EuclideanSpace.single 0 1 := by
  rw [weightedSource, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finsupp.smul_apply, Finsupp.single_eq_same]
  · intro k _ hki
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (hx.ne hki.symm), smul_zero]

theorem weightedSource_support (x : I → Site) {w : I → ℝ} {S : Finset I}
    (hs : ∀ i, i ∉ S → w i = 0) : (weightedSource x w).support ⊆ S.image x := by
  intro y hy
  by_contra hn
  apply Finsupp.mem_support_iff.mp hy
  rw [weightedSource, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · have hiy : x i ≠ y := fun he => hn (Finset.mem_image.mpr ⟨i, hi, he⟩)
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hiy.symm, smul_zero]
  · rw [hs i hi, zero_smul, Finsupp.zero_apply]

theorem exists_weighted_green_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] (x : I → Site) (w : I → ℝ)
      (S : Finset I) (R D : ℝ), Function.Injective x → (∀ i, |w i| ≤ 1) →
      (∀ i, i ∉ S → w i = 0) → 1 ≤ R → 0 ≤ D → (S.card : ℝ) ≤ D * R^3 →
      Infrared.greenForm ((R ^ (-(5 : ℝ)/2)) • weightedSource x w) ≤ C * (D^2 + D) := by
  obtain ⟨C,hC,h⟩ := Infrared.exists_greenForm_normalized_bound
  refine ⟨C,hC,?_⟩
  intro I _ x w S R D hx hw hs hR hD hc
  have hsub := weightedSource_support x hs
  have hn (y : Site) (hy : y ∈ (weightedSource x w).support) :
      ‖weightedSource x w y‖ ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hsub hy)
    simpa only [weightedSource_apply hx, norm_smul, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs] using hw i
  have hsum : (∑ _y ∈ (weightedSource x w).support, (1 : ℝ)) ≤ D * R^3 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans hc
  refine (h R D 1 hR hD zero_le_one 1 (weightedSource x w) ?_ ?_).trans_eq (by simp)
  · rw [mul_one]
    exact (Finset.sum_le_sum hn).trans hsum
  · rw [one_pow, mul_one]
    exact (Finset.sum_le_sum fun y hy => pow_le_one₀ (norm_nonneg _) (hn y hy)).trans hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
