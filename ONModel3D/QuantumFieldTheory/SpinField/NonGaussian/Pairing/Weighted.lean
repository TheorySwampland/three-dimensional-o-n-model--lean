module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Color
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Rotation.Ward

/-! The same-color pairing bound of os/cluster.md (2) for finite sums of
spins. Every label has its own nonnegative coefficients on a common finite
set, so the comparison applies before removing a spatial cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical MeasureTheory Finset

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {S : Finset Site}
  {c : ι → Site → ℝ}

/-- The covariance used on an edge of either color. -/
def weightedPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site)
    (c : ι → Site → ℝ) (i j : ι) : ℝ :=
  ∫ σ, weightedSpin S (c i) σ 0 * weightedSpin S (c j) σ 0 ∂ν.toMeasure

theorem weightedPair_nonneg (hp : HasPositiveSpinMoments ν)
    (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x) (i j : ι) : 0 ≤ weightedPair ν S c i j := by
  have h : ∀ k : Fin 2, ∀ x ∈ S, 0 ≤ ![c i,c j] k x := by
    intro k
    fin_cases k
    · exact hc i
    · exact hc j
  simpa only [weightedPair,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using!
    weighted_nonneg hp (fun _ => 0) h

theorem weighted_exchange (hs : IsSpinSymmetric ν) (S : Finset Site) (c : ι → Site → ℝ)
    (s : Finset ι) (a b : Fin (2 : ℕ+)) :
    (∫ σ, ∏ k ∈ s, weightedSpin S (c k) σ a ∂ν.toMeasure) =
    (∫ σ, ∏ k ∈ s, weightedSpin S (c k) σ b ∂ν.toMeasure) := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)
  have h (v : SpinSpace 2) : U v b = v a := by
    change v (Equiv.swap a b b) = v a
    rw [Equiv.swap_apply_right]
  simpa only [weightedSpin_rotate,h] using hs.integral_rotate U
    (continuous_finsetProd s fun k _ => continuous_weightedSpin_apply 2 S (c k) b)

variable [LinearOrder ι]

/-- Select the partner of one marked label by the Ward identity. -/
theorem weighted_axis_le (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (ho : OppositeAxes ν 0 1) (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x) (s : Finset ι) :
    (∫ σ, ∏ k ∈ s, weightedSpin S (c k) σ 0 ∂ν.toMeasure) ≤
      pairSum (weightedPair ν S c) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    let i := s.min' hne
    have hi : i ∈ s := s.min'_mem hne
    have he (σ : SpinConfiguration 2) :
        ∏ k ∈ s, weightedSpin S (c k) σ 0 =
          weightedSpin S (c i) σ 0 * ∏ k ∈ s.erase i, weightedSpin S (c k) σ 0 :=
      (mul_prod_erase _ _ hi).symm
    simp_rw [he]
    rw [ward_product hs S c (s.erase i) i,pairSum_step _ hi s.min'_le]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij := (mem_erase.mp hj).1.symm
    have h := weighted_subword_opposite ho ((s.erase i).erase j) {i,j} hc
    rw [weighted_exchange hs S c {i,j} 1 0] at h
    simp only [prod_pair hij] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ih _ (erase_pair_ssubset hi j))
      (weightedPair_nonneg hp hc i j)

omit [LinearOrder ι] in
private theorem split_product (l : ι → Fin 2) (s : Finset ι) (v : ι → Fin 2 → ℝ) :
    ∏ k ∈ s, v k (l k) =
      (∏ k ∈ s with l k = 0, v k 0) * ∏ k ∈ s with l k = 1, v k 1 := by
  have h2 : ∀ a : Fin 2, a ≠ 0 ↔ a = 1 := by decide
  rw [← prod_filter_mul_prod_filter_not s (fun k => l k = 0)]
  simp only [h2]
  exact congrArg₂ (· * ·) (prod_congr rfl fun k hk => congrArg (v k) (mem_filter.mp hk).2)
    (prod_congr rfl fun k hk => congrArg (v k) (mem_filter.mp hk).2)

/-- A separate Wick bound for every component word, without any disjointness
requirement on its spin coefficients. -/
theorem weighted_le_sameColor (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (ho : OppositeAxes ν 0 1) (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x)
    (l : ι → Fin 2) (s : Finset ι) :
    (∫ σ, ∏ k ∈ s, weightedSpin S (c k) σ (l k) ∂ν.toMeasure) ≤
      pairSum (sameColor l (weightedPair ν S c)) s := by
  let A := s.filter fun k => l k = 0
  let B := s.filter fun k => l k = 1
  have he (σ : SpinConfiguration 2) := split_product l s
    (fun k a => weightedSpin S (c k) σ a)
  simp_rw [he]
  rw [pairSum_sameColor]
  refine (weighted_subword_opposite ho A B hc).trans ?_
  rw [weighted_exchange hs S c B 1 0]
  exact mul_le_mul (weighted_axis_le hs hp ho hc A) (weighted_axis_le hs hp ho hc B)
    (weighted_subword_nonneg hp B 0 hc) (pairSum_nonneg (weightedPair_nonneg hp hc) A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
