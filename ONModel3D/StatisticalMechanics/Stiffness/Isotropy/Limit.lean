module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Monotone
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Scaling
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Kernel

/-! Every pointwise scaling limit of the twist symbols has the symmetries,
profiles and modulus of an isotropic current symbol. The limits are taken
along an ultrafilter, and no compactness of a family of functions is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Ward
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ} {C ρ : ℝ}
  {ι : Type} {U : Ultrafilter ι} {τ : ι → ℝ} {M : Momentum → Fin 3 → Fin 3 → ℝ}

theorem smul_vec (t x y z : ℝ) : t • (![x, y, z] : Momentum) = ![t * x, t * y, t * z] := by
  funext i
  fin_cases i <;> simp

theorem eventually_punctured (hτ : Tendsto τ U (𝓝[>] 0)) {κ : Momentum} (hκ : κ ≠ 0) :
    ∀ᶠ n in U, τ n • κ ∈ interior zone \ {0} := by
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t • κ ∈ interior zone := by
    have hc : Continuous fun t : ℝ => t • κ := continuous_id.smul continuous_const
    have h0 : (0:ℝ) • κ ∈ interior zone := by
      rw [zero_smul]
      exact mem_interior_iff.mpr fun _ => by simp [Real.pi_pos]
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0))
  filter_upwards [hτ.eventually hi, hτ.eventually self_mem_nhdsWithin] with n h₁ h₂
  exact ⟨h₁, smul_ne_zero (ne_of_gt h₂) hκ⟩

theorem limit_turn (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T)
    (hM : ∀ κ i j, Tendsto (fun n => tensor F (τ n • κ) i j) U (𝓝 (M κ i j)))
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (κ : Momentum) (l m : Fin 3) :
    M κ (π l) (π m) = ε l * ε m * M (fun i => ε i * κ (π i)) l m := by
  refine tendsto_nhds_unique (hM κ (π l) (π m)) (((hM _ l m).const_mul (ε l * ε m)).congr fun n => ?_)
  rw [tensor_turn h hr hT π ε hε]
  congr 2
  funext i
  simp only [turnMap, Pi.smul_apply, smul_eq_mul]
  ring

theorem limit_closed (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (hg : IsGibbsState β ν) (hτ : Tendsto τ U (𝓝[>] 0))
    (hM : ∀ κ i j, Tendsto (fun n => tensor F (τ n • κ) i j) U (𝓝 (M κ i j)))
    (κ : Momentum) (j : Fin 3) : ∑ i, κ i * M κ i j = 0 := by
  have hl : Tendsto (fun n => ∑ i, Real.sin (τ n * (κ i / 2)) / τ n * tensor F (τ n • κ) i j) U
      (𝓝 (∑ i, κ i / 2 * M κ i j)) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_sin_scale (κ i / 2)).comp hτ).mul (hM κ i j)
  have hz : ∑ i, κ i / 2 * M κ i j = 0 := by
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr fun n => ?_)
    have := tensor_closed h hr hT hg (τ n • κ) j
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc] at this
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, this, zero_div]
  have he : ∑ i, κ i * M κ i j = 2 * ∑ i, κ i / 2 * M κ i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, hz, mul_zero]

theorem limit_modulus (hF : ∀ i j, IsScaleRegular 0 (F i j)) (hτ : Tendsto τ U (𝓝[>] 0))
    (hM : ∀ κ i j, Tendsto (fun n => tensor F (τ n • κ) i j) U (𝓝 (M κ i j)))
    (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ κ l : Momentum, κ ≠ 0 →
      momentumSq (l - κ) ≤ δ * momentumSq κ → ∀ i j, |M l i j - M κ i j| ≤ ε := by
  choose d hd hm using fun i j => (hF i j).modulus ε hε
  obtain ⟨δ, hδ, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ i j, δ ≤ d i j := by
    refine ⟨min (1/2) (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 => d p.1 p.2),
      lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun p _ => hd _ _), min_le_left _ _,
      fun i j => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, j)))⟩
  refine ⟨δ, hδ, fun κ l hκ hl i j => ?_⟩
  have hs := momentumSq_pos hκ
  have hl₀ : l ≠ 0 := by
    rintro rfl
    have : momentumSq (0 - κ) = momentumSq κ := by simp [momentumSq]
    rw [this] at hl
    nlinarith [hle.1]
  have hsmall (v : Momentum) : ∀ᶠ n in U, ∀ a, |(τ n • v) a| ≤ 1 := by
    refine Filter.eventually_all.mpr fun a => ?_
    have hc : Continuous fun t : ℝ => |t * v a| := by fun_prop
    have ht : Tendsto (fun t : ℝ => |t * v a|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hτ.eventually (ht.eventually (ge_mem_nhds one_pos)))
  refine le_of_tendsto ((hM l i j).sub (hM κ i j)).abs ?_
  filter_upwards [eventually_punctured hτ hκ, eventually_punctured hτ hl₀, hsmall κ, hsmall l]
    with n h₁ h₂ h₃ h₄
  have hq (v : Momentum) : momentumSq (τ n • v) = τ n^2 * momentumSq v := by
    simp only [momentumSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have := hm i j (τ n • κ) (τ n • l) h₁.2 h₃ h₄ (by
    rw [← smul_sub, hq, hq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_right (hle.2 i j) hs.le)) (sq_nonneg _))
  rw [pow_zero, one_mul] at this
  rw [tensor, tensor, cut_eq h₁, cut_eq h₂, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
