module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PairBound
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LowerCharge
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.MeshLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflected

/-! The finite source estimate is unconditional for every distinct pair.
A preliminary Euclidean extraction on a stationary periodic cluster point
already gives a nonzero field, with the same mixed moments and time
reflection. Purity and positivity on signed windows are separate steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {a : ℕ → Spacing} {μ : FieldLaw N}

theorem dyadicPairBound (h : i ≠ j) : DyadicPairBound i j :=
  fun _ hb => Eventually.of_forall fun k => Charge.torus_pair_bound h hb.le (dyadicProjection k)

theorem distinct_axes (hn : 2 ≤ N.val) : ∃ i j : Fin N, i ≠ j := by
  have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact hn)
  exact exists_pair_ne _

theorem IsLowerLimit.linear (hν : IsLowerLimit ν) (hn : 2 ≤ N.val) (hz : ZeroPhase N) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 0 < r → c * r ≤ susceptibility ν r := by
  obtain ⟨i,j,hij⟩ := distinct_axes hn
  have hb := criticalBeta_pos N
  exact ⟨_,by positivity,fun r _ => (hν.growth hz hij (dyadicPairBound hij)).2 r⟩

theorem IsLowerLimit.spinInput (hν : IsLowerLimit ν) (hn : 2 ≤ N.val) (hz : ZeroPhase N)
    (hp : IsPureGibbsState (criticalBeta N) ν) : ReflectedSpinInput ν := by
  obtain ⟨_,_,h⟩ := distinct_axes hn
  exact hν.input hz h (dyadicPairBound h) hp

theorem plateau_of_isotropic {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
    (ht : IsTranslationInvariant ν) (ho : IsIsotropic ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun k => ν.map (F (a k))) μ) (i : Fin N) :
    1 / (N : ℝ) ≤ ∫ ω, (ω (componentTest i plateau))^2 ∂μ.toMeasure := by
  apply ge_of_tendsto (hF.power_tendsto hl _ 2)
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with k hk
  let n := meshRadius (a k)
  have h0 : (0 : Site) ∈ box n := by simp [box,Fintype.mem_piFinset]
  have h := pair_lower_of_plateau (spinSymmetric_of_isotropic ho) ht hF (a k) i plateau plateau
    plateau_nonneg plateau_nonneg (box n) (box n) (by
      intro x hx d hd
      have hx' : x ∈ box (2*n) := by simpa using add_mem_double_box hx h0
      rw [plateau_sample hk hx',plateau_sample hk (add_mem_double_box hx hd),one_mul])
  simp only [← sq] at h
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← amplitude_sq_mul hg (meshRadius_pos (a k))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast cube_le_card_box n) (susceptibility_pos hg n).le) (sq_nonneg _)

/-- This statement does not use a uniqueness assumption on Gibbs states.
It exposes the common mixed Euclidean subsequence before purity is proved. -/
theorem exists_periodic_mesh (hn : 2 ≤ N.val) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration N → Field N),
      IsTranslationInvariant ν ∧ IsGibbsState (criticalBeta N) ν ∧ IsIsotropic ν ∧
      IsLatticeField z F ∧ ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N),
          StrictMono k ∧ Vanishing (a ∘ k) ∧
          HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
          RepresentsMoments μ M ∧ JointConvergence ν (a ∘ k) M jointFilter ∧
          JointReflectionPositive M ∧
          (∀ f : SpinTest N, (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
          (∀ i : Fin N, 1 / (N : ℝ) ≤ ∫ ω, (ω (componentTest i plateau))^2 ∂μ.toMeasure) ∧
          μ.toMeasure ≠ Measure.dirac 0 := by
  obtain ⟨i,j,hij⟩ := distinct_axes hn
  obtain ⟨ν,φ,hφ,hu,ht,hg,ho⟩ := exists_critical_periodic_limit N
  have hb := criticalBeta_pos N
  obtain ⟨hp,he,_⟩ := periodic_charge_bounds (β := fun _ => criticalBeta N) hij
    (Eventually.of_forall fun _ => hb.le) hu
    (hφ.tendsto_atTop.eventually (dyadicPairBound hij _ hb))
  have hc := cubic_of_tendsto hu (Eventually.of_forall fun _ => cubic_torus N _ _)
  have hr := timeReflection_of_dyadic hφ.tendsto_atTop (t := fun _ => criticalBeta N) hu
  let z := varianceUnit ν hp.twoPoint_nonneg
  have hF := isLatticeField (N := N) z
  refine ⟨ν,z,latticeField z,ht,hg,ho,hF,fun a ha => ?_⟩
  obtain ⟨k,μ,hk,hl⟩ := he.exists_fieldLimit_subseq ht hF a
  obtain ⟨M,hm,hM⟩ := exists_joint_limit ht hp he hF hl
  have hv := ha.subseq hk
  have hlow := plateau_of_isotropic ht ho hF hv hl
  refine ⟨k,μ,M,hk,hv,hl,hm,hM,hM.positive hr hc,?_,hlow,?_⟩
  · intro f
    have hs := (hl.2 1 (fun _ => f)).2.2
    have hzero := magnetization_eq_zero_of_neg (ho (LinearIsometryEquiv.neg ℝ))
    simp only [mixedMoment,Fin.prod_univ_one,hF.integral_zero ht hzero] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  · intro hμ
    have hi := hlow i
    rw [hμ,integral_dirac] at hi
    simp at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
