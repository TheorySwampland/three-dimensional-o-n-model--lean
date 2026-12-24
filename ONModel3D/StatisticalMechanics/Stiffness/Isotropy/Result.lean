module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.LimitProfile
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Rigidity
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit

/-! The twist of a homogeneous phase has an isotropic limit at zero momentum.
Every scaling limit equals the same multiple of the transverse projector. The
modulus of continuity then compares each momentum with its direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Ward
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ}

theorem momentumSq_smul (t : ℝ) (k : Momentum) : momentumSq (t • k) = t^2 * momentumSq k := by
  simp only [momentumSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem transverse_smul {t : ℝ} (ht : t ≠ 0) (k : Momentum) (i j : Fin 3) :
    transverse (t • k) i j = transverse k i j := by
  rw [transverse, transverse, momentumSq_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, show t * k i * (t * k j) = t^2 * (k i * k j) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

theorem continuousAt_transverse {k : Momentum} (hk : k ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun k => transverse k i j) k :=
  continuousAt_const.sub ((((continuous_apply i).mul (continuous_apply j)).continuousAt).div
    continuous_momentumSq.continuousAt (momentumSq_pos hk).ne')

private theorem isCompact_sphere : IsCompact {v : Momentum | momentumSq v = 1} := by
  refine (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => (-1:ℝ)) fun _ => 1)).of_isClosed_subset
    (isClosed_eq continuous_momentumSq continuous_const) fun v hv => ?_
  have hi (i : Fin 3) : |v i| ≤ 1 := by
    refine (sq_le_one_iff_abs_le_one _).mp ?_
    rw [← (hv : momentumSq v = 1)]
    exact Finset.single_le_sum (f := fun i => (v i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

private theorem exists_bound (hF : ∀ i j, IsScaleRegular 0 (F i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, ∀ k ∈ zone, k ≠ 0 → ‖F i j k‖ ≤ C := by
  choose c hc using fun i j => (hF i j).bound
  refine ⟨∑ i, ∑ j, |c i j|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i j k hk h₀ => ?_⟩
  have := hc i j k hk h₀
  rw [pow_zero, one_mul] at this
  refine this.trans ((le_abs_self _).trans ?_)
  exact (Finset.single_le_sum (f := fun j => |c i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |c i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- Along every ultrafilter the scaled symbols have an isotropic limit. -/
private theorem exists_limit (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (hg : IsGibbsState β ν) (hF : ∀ i j, IsScaleRegular 0 (F i j)) {ρ : ℝ}
    (hρ : Tendsto (fun t : ℝ => tensor F ![0, t, t] 0 0) (𝓝[>] 0) (𝓝 ρ))
    {U : Ultrafilter Momentum} {τ : Momentum → ℝ} (hτ : Tendsto τ U (𝓝[>] 0)) :
    ∃ M : Momentum → Fin 3 → Fin 3 → ℝ, IsCurrentLimit M ρ ∧
      ∀ κ i j, Tendsto (fun k => tensor F (τ k • κ) i j) U (𝓝 (M κ i j)) := by
  obtain ⟨C, h₀, hC⟩ := exists_bound hF
  have hex (κ : Momentum) (i j : Fin 3) :
      ∃ x : ℝ, Tendsto (fun k => tensor F (τ k • κ) i j) U (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := (isCompact_Icc : IsCompact (Icc (-C) C)).ultrafilter_le_nhds
      (U.map fun k => tensor F (τ k • κ) i j) (by
        rw [le_principal_iff]
        change ∀ᶠ k in (U : Filter Momentum), tensor F (τ k • κ) i j ∈ Icc (-C) C
        exact Filter.Eventually.of_forall fun k =>
          abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_cut_le (hC i j) h₀ _)))
    exact ⟨x, hx⟩
  choose M hM using hex
  refine ⟨M, ⟨limit_turn h hr hT hM, fun κ i j => ?_, limit_closed h hr hT hg hτ hM,
    limit_modulus hF hτ hM, fun _ _ hn => limit_axis h hr hT h₀ hC hτ hM hn,
    fun _ _ hn => limit_diagonal h hr hT h₀ hC hτ hM hn,
    fun _ hq => limit_tangent h hr hT h₀ hC hτ hM hq, fun _ ht => limit_level hτ hM hρ ht⟩, hM⟩
  refine tendsto_nhds_unique (hM κ i j) ((hM κ j i).congr fun k => ?_)
  rw [tensor_symm h hr hT]

theorem tendsto_response (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (hg : IsGibbsState β ν) (hF : ∀ i j, IsScaleRegular 0 (F i j)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ i j, Tendsto (fun k => F i j k - (ρ * transverse k i j : ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, h₀, hC⟩ := exists_bound hF
  obtain ⟨ρ, hρ⟩ := exists_level h hr hT h₀ hC
  let τ (k : Momentum) := Real.sqrt (momentumSq k)
  have hτ₀ {k : Momentum} (hk : k ≠ 0) : 0 < τ k := Real.sqrt_pos.mpr (momentumSq_pos hk)
  have hτ : Tendsto τ (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun k hk => hτ₀ hk⟩
    have := (Real.continuous_sqrt.comp continuous_momentumSq).tendsto (0 : Momentum)
    simp only [Function.comp_apply, show momentumSq 0 = 0 by simp [momentumSq], Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨ρ, ?_, fun i j => ?_⟩
  · obtain ⟨M, hM, _⟩ := exists_limit h hr hT hg hF hρ
      (hτ.mono_left (Ultrafilter.of_le (𝓝[≠] (0 : Momentum))))
    exact hM.level_nonneg
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hτU : Tendsto τ U (𝓝[>] 0) := hτ.mono_left hU
  have hne : ∀ᶠ k : Momentum in (U : Filter Momentum), k ≠ 0 := hU self_mem_nhdsWithin
  obtain ⟨M, hM, hlim⟩ := exists_limit h hr hT hg hF hρ hτU
  let u (k : Momentum) := (τ k)⁻¹ • k
  have hu : ∀ᶠ k in U, momentumSq (u k) = 1 := hne.mono fun k hk => by
    rw [momentumSq_smul, inv_pow, Real.sq_sqrt (momentumSq_pos hk).le,
      inv_mul_cancel₀ (momentumSq_pos hk).ne']
  obtain ⟨v, hv, huv⟩ := isCompact_sphere.ultrafilter_le_nhds (U.map u) (by
    rw [le_principal_iff]
    exact hu)
  have huv : Tendsto u U (𝓝 v) := huv
  have hv₀ : v ≠ 0 := by
    rintro rfl
    simp [momentumSq] at hv
  have hs {k : Momentum} (hk : k ≠ 0) : τ k • u k = k := smul_inv_smul₀ (hτ₀ hk).ne' k
  have h₁ : Tendsto (fun k => F i j k - F i j (τ k • v)) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := (hF i j).modulus (ε / 2) (half_pos hε)
    have hd : ∀ᶠ k in U, momentumSq (u k - v) ≤ δ := by
      have := (continuous_momentumSq.tendsto _).comp (huv.sub_const v)
      rw [sub_self, show momentumSq 0 = 0 by simp [momentumSq]] at this
      exact this.eventually (ge_mem_nhds hδ)
    have hone {w : Momentum → Momentum} (hw : Tendsto w U (𝓝 0)) : ∀ᶠ k in U, ∀ a, |w k a| ≤ 1 := by
      refine Filter.eventually_all.mpr fun a => ?_
      have := (((continuous_apply a).tendsto _).comp hw).abs
      simp only [Pi.zero_apply, abs_zero] at this
      exact this.eventually (ge_mem_nhds one_pos)
    have hw₁ : Tendsto (fun k => τ k • v) U (𝓝 0) := by
      simpa using (hτU.mono_right nhdsWithin_le_nhds).smul_const v
    filter_upwards [hd, hne, hone hw₁,
      hone (w := id) (tendsto_id'.mpr (hU.trans nhdsWithin_le_nhds))]
      with k h₁ h₂ h₃ h₄
    have hq : momentumSq (k - τ k • v) ≤ δ * momentumSq (τ k • v) := by
      have he : k - τ k • v = τ k • (u k - v) := by rw [smul_sub, hs h₂]
      rw [he, momentumSq_smul, momentumSq_smul, (hv : momentumSq v = 1), mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    have := hm (τ k • v) k (smul_ne_zero (hτ₀ h₂).ne' hv₀) h₃ h₄ hq
    rw [pow_zero, one_mul] at this
    rw [dist_zero_right]
    exact this.trans_lt (half_lt_self hε)
  have h₂ : Tendsto (fun k => F i j (τ k • v)) U (𝓝 ((ρ * transverse v i j : ℝ) : ℂ)) := by
    rw [← hM.isotropic hv₀]
    refine ((Complex.continuous_ofReal.tendsto _).comp (hlim v i j)).congr' ?_
    filter_upwards [eventually_punctured hτU hv₀] with k hk
    exact tensor_eq h hr hT i j hk
  have h₃ : Tendsto (fun k => ((ρ * transverse k i j : ℝ) : ℂ)) U
      (𝓝 ((ρ * transverse v i j : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul ρ ?_)
    refine ((continuousAt_transverse hv₀ i j).tendsto.comp huv).congr' ?_
    filter_upwards [hne] with k hk
    exact transverse_smul (inv_ne_zero (hτ₀ hk).ne') k i j
  have := (h₁.add h₂).sub h₃
  rw [zero_add, sub_self] at this
  exact this.congr fun k => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory

/-- The response of a homogeneous phase to one skew generator is isotropic. The
proof does not use the bound on the number of components. -/
theorem exists_response {N : ℕ+} (_ : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsPhase β ν) (ht : HasTwistSymbols β ν)
    (T : SpinSpace N →L[ℝ] SpinSpace N) (hT : T.adjoint = -T) :
    ∃ r : ℝ, 0 ≤ r ∧ HasResponse β ν T T r := by
  choose F hF hs using ht T T hT hT
  have hr := QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ
    hν.stationary hν.gibbs hν.length
  obtain ⟨ρ, h₀, hl⟩ := Isotropy.tendsto_response (F := F) hF hr hT hν.gibbs hs
  exact ⟨ρ, h₀, fun i j => ⟨F i j, hF i j, hl i j⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
