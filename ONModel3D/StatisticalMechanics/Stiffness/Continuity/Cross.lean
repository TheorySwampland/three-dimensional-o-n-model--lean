module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Coupled
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Trig

/-! Polarization of the reflected pairing. The mixed kernel of two families
on one side of a mirror pairs with power series on the unit interval, with
the sum of the two weighted masses as constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState Normal)
open scoped ComplexConjugate

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsProbabilityMeasure μ]

theorem Tame.congr {M : ℝ} {a b : ℕ → ℂ} (h : Tame M a) (hb : ∀ j, b j = a j) : Tame M b := by
  rwa [funext hb]

/-- The reflected pairing of two observables is tame. -/
theorem pair_tame (n : Normal) (hμ : IsReflectionPositiveState μ) {P Q : Configuration S → ℝ}
    (hP : ∃ A : Set Site, A.Finite ∧ A ⊆ {y | 0 ≤ n.ht y} ∧ IsLocalL2 μ A P)
    (hQ : ∃ A : Set Site, A.Finite ∧ A ⊆ {y | 0 ≤ n.ht y} ∧ IsLocalL2 μ A Q) :
    Tame ((variance P μ + variance Q μ) / 2) (fun j => (n.pair μ 0 P Q j : ℂ)) := by
  obtain ⟨A,hA,hA0,hP⟩ := hP
  obtain ⟨B,hB,hB0,hQ⟩ := hQ
  have hl (t : ℝ) : IsLocalL2 μ (A ∪ B) (t • P + Q) :=
    ((hP.mono Set.subset_union_left).smul t).add (hQ.mono Set.subset_union_right)
  obtain ⟨m,hm⟩ := pair_moments n hμ (hA.union hB) (Set.union_subset hA0 hB0) (hl 1)
  obtain ⟨m',hm'⟩ := pair_moments n hμ (hA.union hB) (Set.union_subset hA0 hB0) (hl (-1))
  have h := (((Tame.of_moments m hm).add ((Tame.of_moments m' hm').const_mul (-1))).const_mul
    (1 / 4)).congr (b := fun j => (n.pair μ 0 P Q j : ℂ)) fun j => by
      rw [n.pair_smul_add_self hμ 0 hP.memLp hQ.memLp,n.pair_smul_add_self hμ 0 hP.memLp hQ.memLp]
      push_cast
      ring
  refine h.mono ?_
  rw [n.pair_smul_add_self hμ 0 hP.memLp hQ.memLp,n.pair_smul_add_self hμ 0 hP.memLp hQ.memLp]
  have h1 := n.pair_le_variance hμ 0 hP.memLp 0
  have h2 := n.pair_le_variance hμ 0 hQ.memLp 0
  norm_num
  linarith

/-- The variances of the two real parts add up to the weighted mass. -/
theorem combine_variance {F : Frame} {c : Site → ℝ} {G : Torus → ℝ}
    {X : Site → Configuration S → ℝ}
    (hX : ∀ z, F.normal.ht z = 0 → MemLp (X z) 2 μ)
    (hc : ∀ z z', F.normal.ht z = 0 → F.normal.ht z' = 0 →
      covariance (X z) (X z') μ = c (z - z')) (hG : Density c G) (N : ℕ) (g : ℕ × ℕ → ℂ) :
    ∫ t, ‖poly (Frame.index N) g F.site t‖ ^ 2 * G t ∂haar =
      variance (combine F N (fun p => (g p).re) X) μ +
        variance (combine F N (fun p => (g p).im) X) μ := by
  have hv (f : ℕ × ℕ → ℝ) : variance (combine F N f X) μ =
      ∑ p ∈ Frame.index N, ∑ q ∈ Frame.index N, f p * f q * c (F.site p - F.site q) := by
    have hm (p : ℕ × ℕ) : MemLp (f p • X (F.site p)) 2 μ := (hX _ (F.ht_site p)).const_smul _
    have hs : MemLp (combine F N f X) 2 μ := memLp_finsetSum' _ fun p _ => hm p
    rw [← covariance_self hs.aemeasurable,combine,
      covariance_sum_sum' (fun p _ => hm p) (fun p _ => hm p)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [covariance_smul_left,covariance_smul_right,hc _ _ (F.ht_site p) (F.ht_site q)]
    ring
  have hq := hG.quadratic (Frame.index N) g F.site 0
  simp only [wave_zero,one_mul,add_zero] at hq
  rw [sum_complex,← hv,← hv,integral_complex_ofReal] at hq
  have hr := congrArg Complex.re hq
  simpa [Complex.mul_re] using hr

/-- The mixed density in the normal character is tame. -/
theorem cross_tame {F : Frame} {c c₁ c₂ : Site → ℝ} {G G₁ G₂ : Torus → ℝ} {x : Site}
    {X Y : Site → Configuration S → ℝ} (hμ : IsReflectionPositiveState μ)
    (h : Coupled F μ c x X Y) (hG : Density c G) (hG₁ : Density c₁ G₁) (hG₂ : Density c₂ G₂)
    (h₁ : ∀ z z', F.normal.ht z = 0 → F.normal.ht z' = 0 →
      covariance (X z) (X z') μ = c₁ (z - z'))
    (h₂ : ∀ z z', F.normal.ht z = 0 → F.normal.ht z' = 0 →
      covariance (Y z) (Y z') μ = c₂ (z - z')) (N : ℕ) (u : Torus) :
    Tame (∫ t, F.bump N (t - u) * (G₁ t + G₂ t) ∂haar)
      (fun j => ∫ t, wave F.normal.v t ^ j *
        (wave x t * ((F.bump N (t - u) * G t : ℝ) : ℂ)) ∂haar) := by
  let g (p : ℕ × ℕ) : ℂ := (Frame.weight N p : ℂ) * conj (wave (F.site p) u)
  have hc : Continuous fun t => F.bump N (t - u) :=
    (F.continuous_bump N).comp (continuous_id.sub continuous_const)
  have hX (z : Site) (hz : F.normal.ht z = 0) : MemLp (X z) 2 μ := by
    obtain ⟨_,_,_,hA⟩ := h.left z hz
    exact hA.memLp
  have hY (z : Site) (hz : F.normal.ht z = 0) : MemLp (Y z) 2 μ := by
    obtain ⟨_,_,_,hA⟩ := h.right z hz
    exact hA.memLp
  have hm : ∫ t, F.bump N (t - u) * (G₁ t + G₂ t) ∂haar =
      (variance (combine F N (fun p => (g p).re) X) μ +
        variance (combine F N (fun p => (g p).im) X) μ) +
      (variance (combine F N (fun p => (g p).re) Y) μ +
        variance (combine F N (fun p => (g p).im) Y) μ) := by
    rw [← combine_variance hX h₁ hG₁,← combine_variance hY h₂ hG₂]
    simp only [mul_add]
    rw [integral_add (hG₁.integrable_mul hc) (hG₂.integrable_mul hc)]
    simp only [F.bump_sub]
    rfl
  have hl := combine_local h.left N
  have hr := combine_local h.right N
  have hrr := pair_tame F.normal hμ (hl fun p => (g p).re) (hr fun p => (g p).re)
  have hii := pair_tame F.normal hμ (hl fun p => (g p).im) (hr fun p => (g p).im)
  have hir := pair_tame F.normal hμ (hl fun p => (g p).im) (hr fun p => (g p).re)
  have hri := pair_tame F.normal hμ (hl fun p => (g p).re) (hr fun p => (g p).im)
  have ht := (hrr.add hii).add ((hir.add (hri.const_mul (-1))).const_mul Complex.I)
  refine (ht.congr fun j => ?_).mono ?_
  · have hq := hG.quadratic (Frame.index N) g F.site (x + j • F.normal.v)
    rw [sum_complex,← h.pair_combine hμ,← h.pair_combine hμ,← h.pair_combine hμ,
      ← h.pair_combine hμ] at hq
    simp only [neg_one_mul,← sub_eq_add_neg]
    refine Eq.trans ?_ hq
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [wave_add,wave_nsmul,F.bump_sub,← mul_assoc,mul_comm (wave x t)]
  · rw [hm,Complex.norm_I,norm_neg,norm_one]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
