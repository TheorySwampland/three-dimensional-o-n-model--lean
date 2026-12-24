module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Upper
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Soft
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Covariance
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Matrix
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Result

/-! The twist response of a coordinate rotation is zero when the curvatures
at transverse frequencies, or the pressure increases of small rotations, have
zero as a limit point. Cubic symmetry carries the bound of one normal symbol to
the other two, and positivity controls the mixed symbols. No isotropic form of
the response is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter MeasureTheory Isotropy PhaseDiagram
open FixedCenter.Large (stiffness side bulkRate)
open scoped ComplexOrder Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p q : Fin N}

theorem tendsto_momentumSq : Tendsto momentumSq (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous momentumSq := by
    unfold momentumSq
    fun_prop
  have h := hc.tendsto 0
  rw [show momentumSq 0 = 0 by simp [momentumSq]] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem eventually_interior : ∀ᶠ k : Momentum in 𝓝[≠] 0, k ∈ interior zone ∧ k ≠ 0 := by
  have h : ∀ᶠ k : Momentum in 𝓝[≠] 0, k ∈ interior zone := nhdsWithin_le_nhds
    (isOpen_interior.mem_nhds (Vanish.mem_interior_zone fun j => by simp))
  exact h.and self_mem_nhdsWithin

/-- The normal symbol of the first direction vanishes at zero momentum. -/
theorem tendsto_normal (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hpq : p ≠ q)
    (hν : IsPhase β (isotropicState N β)) (hs : IsSoft β p q) :
    Tendsto (twistSymbol β (isotropicState N β) (basicRotation p q) (basicRotation p q) 0 0)
      (𝓝[≠] 0) (𝓝 0) := by
  let F := twistSymbol β (isotropicState N β) (basicRotation p q) (basicRotation p q) 0 0
  have hT := basicRotation_skew p q
  have hF : HasSymbol (twist β (isotropicState N β) (basicRotation p q) (basicRotation p q) 0 0)
      0 F := by
    have h := (hasSymbol_twistSymbol hβ hν hT hT 0 0).1
    rwa [show midpoint 0 0 = 0 by funext i; simp [midpoint]] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hf⟩ := hs (ε / 2) (half_pos hε)
  have hm := (tendsto_momentumSq.const_mul (β * d ^ 2)).eventually
    (gt_mem_nhds (show β * d ^ 2 * 0 < ε / 2 by rw [mul_zero]; exact half_pos hε))
  filter_upwards [hm, eventually_interior] with k h1 hk
  have h2 := symbol_upper hβ hz hpq hF hd hf hk.1 hk.2
  have h3 : 0 ≤ F k :=
    (twistMatrix_posSemidef hβ hν hT (interior_subset hk.1) hk.2).diag_nonneg (i := 0)
  rw [dist_zero_right, show twistSymbol β (isotropicState N β) (basicRotation p q)
    (basicRotation p q) 0 0 k = F k from rfl]
  have h4 := congrArg Complex.re (Complex.norm_of_nonneg' h3)
  rw [Complex.ofReal_re] at h4
  linarith only [h1, h2, h4]

/-- Every normal symbol vanishes at zero momentum, by cubic symmetry. -/
theorem tendsto_diagonal (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hpq : p ≠ q)
    (hν : IsPhase β (isotropicState N β)) (hs : IsSoft β p q) (i : Fin 3) :
    Tendsto (twistSymbol β (isotropicState N β) (basicRotation p q) (basicRotation p q) i i)
      (𝓝[≠] 0) (𝓝 0) := by
  have hT := basicRotation_skew p q
  have hr := QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ hν.stationary
    hν.gibbs hν.length
  have hF : HasTensor β (isotropicState N β) (basicRotation p q)
      (twistSymbol β (isotropicState N β) (basicRotation p q) (basicRotation p q)) :=
    fun i j => (hasSymbol_twistSymbol hβ hν hT hT i j).1
  let π := Equiv.swap 0 i
  have hπ : π 0 = i := Equiv.swap_apply_left 0 i
  have h1 (k : Momentum) (hk : k ∈ interior zone \ {0}) := hF.turn hr hT π (e := fun _ => 1)
    (fun _ => Or.inl rfl) 0 0 hk
  have ht : Tendsto (turnMap π fun _ => ((1:ℤ) : ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (continuous_turnMap (π := π) (ε := fun _ => ((1:ℤ) : ℝ))).tendsto 0
      rw [show turnMap π (fun _ => ((1:ℤ) : ℝ)) 0 = 0 by funext i; simp [turnMap]] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_interior] with k hk
      exact (turnMap_mem_punctured (fun _ => Or.inl (by norm_num)) ⟨hk.1, hk.2⟩).2
  refine ((tendsto_normal hβ hz hpq hν hs).comp ht).congr' ?_
  filter_upwards [eventually_interior] with k hk
  have h2 := h1 k ⟨hk.1, hk.2⟩
  rw [hπ] at h2
  rw [h2, Function.comp_apply]
  simp

/-- The response of a coordinate rotation is zero. -/
theorem hasResponse_zero_of_soft (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q) (hs : IsSoft β p q) :
    HasResponse β ν (basicRotation p q) (basicRotation p q) 0 := by
  obtain ⟨hν, rfl⟩ := isPhase_isotropic hβ hz ht hg
  have hT := basicRotation_skew p q
  intro i j
  refine ⟨_, (hasSymbol_twistSymbol hβ hν hT hT i j).1, ?_⟩
  simp only [zero_mul, Complex.ofReal_zero, sub_zero]
  have h := ((tendsto_diagonal hβ hz hpq hν hs i).norm.mul
    (tendsto_diagonal hβ hz hpq hν hs j).norm).sqrt
  simp only [norm_zero, mul_zero, Real.sqrt_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_interior] with k hk
  exact Real.le_sqrt_of_sq_le (Vanish.norm_sq_le_of_posSemidef
    (twistMatrix_posSemidef hβ hν hT (interior_subset hk.1) hk.2) i j)

/-- The response is zero when the curvatures vanish at low frequencies. -/
theorem hasResponse_zero_of_bulkStiffness (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (hs : Tendsto (Merge.bulkStiffness β p q) atTop (𝓝 0)) :
    HasResponse β ν (basicRotation p q) (basicRotation p q) 0 :=
  hasResponse_zero_of_soft hβ hz ht hg hpq (isSoft_of_tendsto_bulkStiffness hβ.le hpq hs)

/-- The response is zero when the pressure increases of small rotations vanish. -/
theorem hasResponse_zero_of_bulkRate (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (hs : Tendsto (bulkRate β p q) (𝓝[>] 0) (𝓝 0)) :
    HasResponse β ν (basicRotation p q) (basicRotation p q) 0 :=
  hasResponse_zero_of_soft hβ hz ht hg hpq (isSoft_of_tendsto_bulkRate hβ.le hpq hs)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
