module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Lower
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Phase

/-! The Ward lower bound for the stiffness of a homogeneous phase. A plane
rotation of the magnetization costs at least the square of its length divided
by the transverse spin amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The bound for an arbitrary skew generator and a direction perpendicular
to the magnetization. -/
theorem ward_lower_of_skew (hβ : 0 < β) (hν : IsPhase β ν) (ht : HasTwistSymbols β ν)
    (hs : HasSpinSymbols ν) {T : SpinSpace N →L[ℝ] SpinSpace N} (hT : T.adjoint = -T)
    {u : SpinSpace N} (hu : ⟪u,magnetization ν⟫_ℝ = 0) {ρ A : ℝ} (hr : HasResponse β ν T T ρ)
    (hA : ∃ G : Momentum → ℂ, HasSymbol (spinKernel ν u u) 0 G ∧
      Tendsto (fun k => momentumSq k * G k) (𝓝[≠] 0) (𝓝 (A : ℂ))) (hp : 0 < A) :
    ⟪u,T (magnetization ν)⟫_ℝ ^ 2 ≤ ρ * A := by
  have hrp := QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ
    hν.stationary hν.gibbs hν.length
  choose F hF hreg using ht T T hT hT
  choose C hC using fun i => (hreg i i).bound
  obtain ⟨G,hG,hgr⟩ := hs u u
  obtain ⟨D,hD⟩ := hgr.bound
  have hz : interior zone ∈ 𝓝 (0 : Momentum) := by
    refine isOpen_interior.mem_nhds ?_
    change (0 : Momentum) ∈ interior (Ward.cube 3)
    rw [Ward.interior_cube]
    exact fun _ _ => ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
  have hn : ∀ᶠ k : Momentum in 𝓝[≠] 0, k ∈ interior (Ward.cube 3) ∧ k ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hz,self_mem_nhdsWithin] with k h₁ h₂
    exact ⟨h₁,h₂⟩
  refine Ward.response_lower hrp hν.gibbs hT hu hF hG
    (C := ∑ i, |C i|) (D := D) (fun i k hk h0 => ?_) (fun k hk h0 => ?_) ?_ ?_ hp
  · have h := hC i k hk h0
    rw [pow_zero,one_mul] at h
    exact h.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · simpa only [pow_one] using hD k hk h0
  · obtain ⟨H,hH,hl⟩ := hr 0 0
    refine hl.congr' ?_
    filter_upwards [hn] with k hk
    rw [Ward.symbol_unique hH (hF 0 0) hk.1 hk.2]
    simp
  · obtain ⟨H,hH,hl⟩ := hA
    refine hl.congr' ?_
    filter_upwards [hn] with k hk
    rw [Ward.symbol_unique hH hG hk.1 hk.2]

/-- The square of the magnetization is at most the product of the stiffness
and the transverse spin amplitude. -/
theorem ward_lower (hβ : 0 < β) (hν : IsPhase β ν) {e q : Fin N} (hqe : q ≠ e) {m : ℝ}
    (hm : magnetization ν = m • EuclideanSpace.single e (1:ℝ)) {a : Spin N}
    (ha : a.val = EuclideanSpace.single e (1:ℝ)) (ht : HasTwistSymbols β ν)
    (hs : HasSpinSymbols ν) {ρ A : ℝ}
    (hr : HasResponse β ν (basicRotation e q) (basicRotation e q) ρ)
    (hA : HasSpinAmplitude ν a A) (hp : 0 < A) : m ^ 2 ≤ ρ * A := by
  let u : SpinSpace N := EuclideanSpace.single q 1
  have hu : ⟪u,EuclideanSpace.single e (1:ℝ)⟫_ℝ = 0 := by
    simp [u,EuclideanSpace.inner_single_left,hqe]
  have huu : ⟪u,u⟫_ℝ = 1 := by simp [u]
  have hv : ⟪u,basicRotation e q (magnetization ν)⟫_ℝ = m := by
    rw [Ward.basicRotation_mean hqe hm,real_inner_smul_right,huu,mul_one]
  rw [← hv]
  refine ward_lower_of_skew hβ hν ht hs (Ward.basicRotation_skew e q)
    (by rw [hm,real_inner_smul_right,hu,mul_zero]) hr ?_ hp
  obtain ⟨G,hG,hl⟩ := hA u u
  refine ⟨G,hG,?_⟩
  rwa [huu,ha,hu,zero_mul,sub_zero,mul_one] at hl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
