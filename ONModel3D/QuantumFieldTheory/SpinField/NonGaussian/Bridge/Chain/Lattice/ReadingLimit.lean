module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Reading

/-! Comparison and convergence of windowed box readings. The box reading is at most the free smeared word times the units of the fixed labels, approaches it in large boxes, and stays of the order of those units whenever all labels are separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open StatisticalMechanics.PhaseDiagram.XY
open Harmonic (Label value kernel norm_pos)
open Harmonic.Scale (Control Restricted Gap)
open Harmonic.Spatial (point point_dist)
open Long.Profile (Selected)
open scoped Topology
variable {κ l : Type} [Fintype κ] [Fintype l] [DecidableEq κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {n L : ℕ} {p : κ → Point 2 → ℝ} {q : κ ⊕ l → Label} {M η C t : ℝ}

theorem sum_tuple (Λ : Finset Site) (F : (κ → Site) → ℝ) :
    ∑ x : κ → ↥Λ, F (fun k => (x k).val) = ∑ x ∈ Fintype.piFinset fun _ : κ => Λ, F x := by
  refine Finset.sum_nbij (fun x k => (x k).val) (fun x _ => Fintype.mem_piFinset.mpr fun k => (x k).property)
    (fun x _ y _ h => funext fun k => Subtype.ext (congrFun h k)) (fun x hx => ?_) fun x _ => rfl
  exact ⟨fun k => ⟨x k,Fintype.mem_piFinset.mp (Finset.mem_coe.mp hx) k⟩,Finset.mem_coe.mpr (Finset.mem_univ _),rfl⟩

/-- A windowed box reading is at most the free smeared word. -/
theorem reading_le (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ k, Bump (p k) M L) (z : l → ↥Λ) :
    reading Λ ν n p q z ≤ Harmonic.norm ν (2^n) (q ∘ Sum.inr) * smear ν n p q fun i => (z i).val := by
  classical
  have hN := norm_pos hν (2^n) q
  have hP (x : κ → Site) : 0 ≤ ∏ k, p k (point n (x k)) := Finset.prod_nonneg fun k _ => (hp k).nonneg _
  let z' : l → Site := fun i => (z i).val
  rw [reading_law hν,smear_sum hp]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_pos hν _ _).le
  have h₁ : ∑ x : κ → ↥Λ, (∏ k, p k (point n (x k).val)) *
      (value (freeLaw betaChi Λ) q (Sum.elim (fun k => (x k).val) z') / Harmonic.norm ν (2^n) q) ≤
      ∑ x : κ → ↥Λ, integrand ν n p q z' fun k => (x k).val := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hN.le) (hP _)
    have h := word_le hν q (Sum.elim x z)
    rw [word_law] at h
    have he : (fun i => (Sum.elim x z i).val) = Sum.elim (fun k => (x k).val) z' := by
      funext i
      cases i <;> rfl
    rwa [he] at h
  refine h₁.trans ?_
  rw [sum_tuple Λ (integrand ν n p q z')]
  have hi (x : κ → Site) : 0 ≤ integrand ν n p q z' x :=
    mul_nonneg (hP x) (div_nonneg (Dipole.corr_nonneg hν _) hN.le)
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ Fintype.piFinset fun _ : κ => box (L*2^n)),
    Finset.sum_eq_zero (s := Finset.filter (· ∉ Fintype.piFinset fun _ : κ => box (L*2^n)) _) fun x hx => by
      rw [integrand,weight_zero hp (Finset.mem_filter.mp hx).2,zero_mul],add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2) fun x _ _ => hi x

/-- In large boxes the reading approaches the free smeared word. -/
theorem reading_limit (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ k, Bump (p k) M L) (z₀ : l → Site)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ z : l → ↥Λ, (∀ i, (z i).val = z₀ i) →
      |reading Λ ν n p q z / Harmonic.norm ν (2^n) (q ∘ Sum.inr) - smear ν n p q z₀| ≤ ε := by
  classical
  let S := Fintype.piFinset fun _ : κ => box (L*2^n)
  let G (Λ : Finset Site) := (((2:ℝ)^n)^3)⁻¹^Fintype.card κ * ∑ x ∈ S, (∏ k, p k (point n (x k))) *
    (value (freeLaw betaChi Λ) q (Sum.elim x z₀) / Harmonic.norm ν (2^n) q)
  have hG : Tendsto G atTop (𝓝 (smear ν n p q z₀)) := by
    rw [smear_sum hp]
    exact (tendsto_finsetSum _ fun x _ => ((value_limit hν q _).div_const _).const_mul _).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hG ε he,eventually_ge_atTop (box (L*2^n))] with Λ h₁ h₂ z hz
  have hz' : (fun i => (z i).val) = z₀ := funext hz
  have hr : reading Λ ν n p q z / Harmonic.norm ν (2^n) (q ∘ Sum.inr) = G Λ := by
    rw [reading_law hν,mul_div_cancel_left₀ _ (norm_pos hν _ _).ne',hz']
    refine congrArg _ ?_
    rw [sum_tuple Λ fun x => (∏ k, p k (point n (x k))) *
      (value (freeLaw betaChi Λ) q (Sum.elim x z₀) / Harmonic.norm ν (2^n) q)]
    refine (Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ => h₂) fun x _ hx => ?_).symm
    rw [weight_zero hp hx,zero_mul]
  rw [hr]
  exact h₁.le

/-- The separated word bound survives smearing on the same family of radii. -/
theorem smear_bound_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hc : Restricted ν η C P) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1) (hp : ∀ k, Bump (p k) M L) (hM : 0 ≤ M) (q : κ ⊕ l → Label) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, P n → ∀ z : l → Site,
      (∀ x : κ → Site, (∀ k, p k (point n (x k)) ≠ 0) → Gap (Sum.elim x z) (t*(2:ℝ)^n)) →
        smear ν n p q z ≤ K := by
  obtain ⟨K,hK,h⟩ := separated_le_on hν hc hC ht ht' (κ ⊕ l)
  refine ⟨(M^Fintype.card κ*K)*((2*(L:ℝ)+1)^3)^Fintype.card κ,by positivity,?_⟩
  filter_upwards [h] with n hn hs z hz
  have hN := norm_pos hν (2^n) q
  have hterm (x : κ → Site) : integrand ν n p q z x ≤ M^Fintype.card κ*K := by
    by_cases h0 : ∏ k, p k (point n (x k)) = 0
    · rw [integrand,h0,zero_mul]; positivity
    have hk := fun k => Finset.prod_ne_zero_iff.mp h0 k (Finset.mem_univ k)
    refine mul_le_mul ?_ ((div_le_iff₀ hN).mpr (hn hs _ (hz x hk) q)) (div_nonneg (Dipole.corr_nonneg hν _) hN.le)
      (by positivity)
    rw [← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun k _ => (hp k).nonneg _) fun k _ => (hp k).upper _
  have hcard : ((Fintype.piFinset fun _ : κ => box (L*2^n)).card:ℝ) ≤
      ((2*(L:ℝ)+1)^3)^Fintype.card κ*(((2:ℝ)^n)^3)^Fintype.card κ := by
    have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
      StatisticalMechanics.PhaseDiagram.Pressure.box_card,← mul_pow,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith only [hn]) 3) _
  rw [smear_sum hp]
  have hsum := Finset.sum_le_card_nsmul (Fintype.piFinset fun _ : κ => box (L*2^n)) _ _ fun x _ => hterm x
  rw [nsmul_eq_mul] at hsum
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
    (by positivity)).trans_eq ?_
  rw [inv_pow]
  field_simp

/-- A smeared word is bounded when every admissible configuration is separated. -/
theorem smear_bound (hν : IsFreeBoundaryState betaChi ν) (hc : Control ν η C) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1) (hp : ∀ k, Bump (p k) M L) (hM : 0 ≤ M) (q : κ ⊕ l → Label) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ z : l → Site,
      (∀ x : κ → Site, (∀ k, p k (point n (x k)) ≠ 0) → Gap (Sum.elim x z) (t*(2:ℝ)^n)) →
        smear ν n p q z ≤ K :=
  smear_bound_on (P := Selected ν η) hν hc hC ht ht' hp hM q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
