module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Weight

/-!
# Finite rounding of the smooth coefficients

The radius and the chosen cover determine one finite-dimensional
coefficient space. A single finite cover of its bounded ball works
simultaneously on all the lattice meshes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Cover

open Critical QFTInfra.Foundation Metric

variable {ι : Type} [Fintype ι] {r C ε : ℝ} (T : Cover ι r)

theorem round (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : Finset (ι → ℝ), ∀ b : ι → ℝ, (∀ i, |b i| ≤ C) →
      ∃ b' ∈ B, ∀ (a : Spacing) (x : Site), |T.expand a b x - T.expand a b' x| ≤ ε := by
  classical
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let η := ε / (m+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨B,_,hfin,hcov⟩ := (isCompact_closedBall (0 : ι → ℝ) C).finite_cover_balls hη
  refine ⟨hfin.toFinset,fun b hb => ?_⟩
  have h : b ∈ closedBall (0 : ι → ℝ) C := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC.le]
    exact fun i => (Real.norm_eq_abs _).trans_le (hb i)
  obtain ⟨b',hb',he⟩ := Set.mem_iUnion₂.mp (hcov h)
  refine ⟨b',hfin.mem_toFinset.mpr hb',fun a x => ?_⟩
  have ht : ∀ i, |b i - b' i| ≤ η := by
    intro i
    have hv := norm_le_pi_norm (b - b') i
    rw [Pi.sub_apply,Real.norm_eq_abs,← dist_eq_norm] at hv
    exact hv.trans (mem_ball.mp he).le
  rw [expand,expand,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ η ?_).trans ?_
  · intro i _
    rw [← sub_mul, abs_mul,abs_of_nonneg (T.sample_mem i x).1]
    exact (mul_le_mul (ht i) (T.sample_mem i x).2 (T.sample_mem i x).1 hη.le).trans_eq
      (mul_one _)
  rw [Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : m ≤ m+1)
    hη.le).trans_eq (mul_div_cancel₀ _ (by positivity : m+1 ≠ 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Cover
end
