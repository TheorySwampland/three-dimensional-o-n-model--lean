module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Limit

/-! The profiles of a scaling limit across coordinate and diagonal mirrors, and
its values along the diagonal of a coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Ward
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ} {C ρ : ℝ}
  {ι : Type} {U : Ultrafilter ι} {τ : ι → ℝ} {M : Momentum → Fin 3 → Fin 3 → ℝ}
  (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
  (hT : T.adjoint = -T) (h₀ : 0 ≤ C) (hC : ∀ i j, ∀ k ∈ zone, k ≠ 0 → ‖F i j k‖ ≤ C)
  (hτ : Tendsto τ U (𝓝[>] 0))
  (hM : ∀ κ i j, Tendsto (fun n => tensor F (τ n • κ) i j) U (𝓝 (M κ i j)))

include h hr hT

private theorem section_value {a b ω : ℝ} (hω : |a| + |ω| < Real.pi) :
    fluxSection (periodic F) ![2 * a, b] ω = flux (tensor F) ![a + ω, a - ω, b] := by
  have hp : phase (midpoint 1 0) ![a + ω, a - ω, b] = turn ω := by
    rw [phase, turn, mul_comm]
    congr 3
    rw [Fin.sum_univ_three]
    simp [midpoint]
    ring
  have hu : turn (-ω) * turn ω = 1 := by rw [turn_mul, neg_add_cancel]; simp [turn]
  rw [fluxSection_eq hω, periodic_diagonal h hr hT, periodic_diagonal h hr hT, Complex.ofReal_re,
    Complex.ofReal_re, periodic, hp, ← mul_assoc, hu, one_mul, flux, tensor_symm h hr hT _ 0 1]
  rfl

include h₀ hC hτ hM

theorem limit_axis {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) : IsProfile fun ω => M ![ω, p, q] 0 0 := by
  have hP := regular_periodic h hr h₀ hC
  have hre (k : Momentum) : (periodic F 0 0 k).re = tensor F k 0 0 := by
    rw [periodic_diagonal h hr hT, Complex.ofReal_re]
  have hk (ω : ℝ) : (![ω, p, q] : Momentum) ≠ 0 := by
    intro he
    rcases hn with hn | hn
    exacts [hn (congrFun he 1), hn (congrFun he 2)]
  refine profile_of_limit (U := (U : Filter ι)) (τ := τ)
    (f := fun n t => (periodic F 0 0 (Fin.cons t ![τ n * p, τ n * q])).re) hτ ?_ ?_ ?_
  · filter_upwards [eventually_punctured hτ (hk 0)] with n hn'
    rw [smul_vec, mem_punctured_vec] at hn'
    refine ⟨integrable_slice (hP.measurable 0 0) (hP.bound 0 0) _,
      level_hankel (hP.reads 0 0) (hP.measurable 0 0) (hP.bound 0 0) (fun k => ?_)
        (hP.continuousAt 0 0) (normal_positive hr hT) (mem_plane.mpr hn'.1.2) ?_⟩
    · rw [periodic_diagonal h hr hT, Complex.ofReal_re]
    · intro he
      rcases hn'.2 with hz | hz | hz
      exacts [hz (mul_zero _), hz (congrFun he 0), hz (congrFun he 1)]
  · intro ω _
    filter_upwards [eventually_punctured hτ (hk ω)] with n hn'
    rw [smul_vec] at hn'
    simp only [hre, cons_vec]
    refine ⟨continuousAt_line h 0 0 hn', continuousAt_line h 0 0 ?_, tensor_even h hr hT _ _ _ _⟩
    rw [mem_punctured_vec] at hn' ⊢
    rwa [abs_neg, neg_ne_zero]
  · intro ω _
    simp only [hre, cons_vec]
    simpa only [smul_vec] using hM ![ω, p, q] 0 0

theorem limit_diagonal {a b : ℝ} (hn : a ≠ 0 ∨ b ≠ 0) :
    IsProfile fun ω => flux M ![a + ω, a - ω, b] := by
  have hP := regular_periodic h hr h₀ hC
  have hk (ω : ℝ) : (![a + ω, a - ω, b] : Momentum) ≠ 0 := by
    intro he
    have h₁ : a + ω = 0 := congrFun he 0
    have h₂ : a - ω = 0 := congrFun he 1
    rcases hn with hn | hn
    exacts [hn (by linarith), hn (congrFun he 2)]
  have hsmall (x : ℝ) : ∀ᶠ n in U, |τ n * a| + |τ n * x| < Real.pi ∧ |2 * (τ n * a)| < Real.pi ∧
      |τ n * b| < Real.pi := by
    have hc : Continuous fun t : ℝ => |t * a| + |t * x| := by fun_prop
    have hc' : Continuous fun t : ℝ => |2 * (t * a)| := by fun_prop
    have hc'' : Continuous fun t : ℝ => |t * b| := by fun_prop
    have ht : Tendsto (fun t : ℝ => |t * a| + |t * x|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht' : Tendsto (fun t : ℝ => |2 * (t * a)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht'' : Tendsto (fun t : ℝ => |t * b|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc''.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hτ.eventually (ht.eventually (gt_mem_nhds Real.pi_pos))).and
      ((hτ.eventually (ht'.eventually (gt_mem_nhds Real.pi_pos))).and
        (hτ.eventually (ht''.eventually (gt_mem_nhds Real.pi_pos))))
  have hv (n : ι) (ω : ℝ) (hω : |τ n * a| + |τ n * ω| < Real.pi) :
      fluxSection (periodic F) ![2 * (τ n * a), τ n * b] (τ n * ω) =
        flux (tensor F) (τ n • ![a + ω, a - ω, b]) := by
    rw [section_value h hr hT hω, smul_vec, mul_add, mul_sub]
  have hnear (n : ι) (x : ℝ) (hx : |τ n * a| + |x| < Real.pi) :
      fluxSection (periodic F) ![2 * (τ n * a), τ n * b] =ᶠ[𝓝 x]
        fun ω => flux (tensor F) ![τ n * a + ω, τ n * a - ω, τ n * b] := by
    have hc : Continuous fun ω : ℝ => |τ n * a| + |ω| := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with ω hω
    exact section_value h hr hT hω
  have hcont (n : ι) (x : ℝ) (hx : |τ n * a| + |x| < Real.pi)
      (hp : (![τ n * a + x, τ n * a - x, τ n * b] : Momentum) ∈ interior zone \ {0}) :
      ContinuousAt (fluxSection (periodic F) ![2 * (τ n * a), τ n * b]) x := by
    refine ContinuousAt.congr ?_ (hnear n x hx).symm
    have hl : Continuous fun ω : ℝ => (![τ n * a + ω, τ n * a - ω, τ n * b] : Momentum) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const.add continuous_id
      · exact continuous_const.sub continuous_id
      · exact continuous_const
    have ht (i j : Fin 3) : ContinuousAt
        (fun ω : ℝ => tensor F ![τ n * a + ω, τ n * a - ω, τ n * b] i j) x :=
      (Complex.continuous_re.continuousAt.comp (continuousAt_cut (h i j).2.1 hp)).comp
        (f := fun ω : ℝ => (![τ n * a + ω, τ n * a - ω, τ n * b] : Momentum)) hl.continuousAt
    exact ((ht 0 0).add (ht 1 1)).sub ((ht 0 1).const_mul 2)
  refine profile_of_limit (U := (U : Filter ι)) (τ := τ)
    (f := fun n => fluxSection (periodic F) ![2 * (τ n * a), τ n * b]) hτ ?_ ?_ ?_
  · filter_upwards [hsmall 0] with n hn'
    exact ⟨integrable_fluxSection hP _,
      flux_hankel hP (diagonal_positive hr) (mem_plane.mpr hn'.2)⟩
  · intro ω _
    filter_upwards [hsmall ω, eventually_punctured hτ (hk ω), eventually_punctured hτ (hk (-ω))]
      with n h₁ h₂ h₃
    rw [smul_vec] at h₂ h₃
    have e₂ : (![τ n * (a + ω), τ n * (a - ω), τ n * b] : Momentum) =
        ![τ n * a + τ n * ω, τ n * a - τ n * ω, τ n * b] := by rw [mul_add, mul_sub]
    have e₃ : (![τ n * (a + -ω), τ n * (a - -ω), τ n * b] : Momentum) =
        ![τ n * a + -(τ n * ω), τ n * a - -(τ n * ω), τ n * b] := by
      rw [mul_add, mul_sub, mul_neg]
    rw [e₂] at h₂
    rw [e₃] at h₃
    have hneg : |τ n * a| + |-(τ n * ω)| < Real.pi := by rw [abs_neg]; exact h₁.1
    refine ⟨hcont n _ h₁.1 h₂, hcont n _ hneg h₃, ?_⟩
    rw [section_value h hr hT hneg, section_value h hr hT h₁.1,
      sub_neg_eq_add, ← sub_eq_add_neg]
    have hs (x y z : ℝ) : flux (tensor F) ![x, y, z] = flux (tensor F) ![y, x, z] := by
      have := tensor_turn h hr hT (Equiv.swap 0 1) (fun _ => 1) (fun _ => .inl rfl) ![x, y, z] 0 1
      have hk : turnMap (Equiv.swap 0 1) (fun _ => 1) ![x, y, z] = ![y, x, z] := by
        funext i
        fin_cases i
        · simp [turnMap]
        · simp [turnMap]
        · simp [turnMap, show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl]
      rw [hk, Equiv.swap_apply_left, Equiv.swap_apply_right, tensor_symm h hr hT] at this
      rw [flux, flux, this, tensor_swap h hr hT x y z, ← tensor_swap h hr hT y x z]
      ring
    exact hs _ _ _
  · intro ω _
    have hl := (((hM ![a + ω, a - ω, b] 0 0).add (hM ![a + ω, a - ω, b] 1 1)).sub
      ((hM ![a + ω, a - ω, b] 0 1).const_mul 2))
    refine hl.congr' ?_
    filter_upwards [hsmall ω] with n hn'
    exact (hv n ω hn'.1).symm

theorem limit_tangent {q : ℝ} (hq : q ≠ 0) :
    MonotoneOn (fun p => M ![0, p, q] 0 0) (Ioi 0) := by
  intro y hy b hb hyb
  refine le_of_tendsto_of_tendsto (hM ![0, y, q] 0 0) (hM ![0, b, q] 0 0) ?_
  have hz (x : ℝ) : (![0, x, q] : Momentum) ≠ 0 := fun he => hq (congrFun he 2)
  filter_upwards [eventually_punctured hτ (hz b), hτ.eventually self_mem_nhdsWithin] with n h₁ h₂
  rw [smul_vec, mem_punctured_vec] at h₁
  have hp : 0 < τ n := h₂
  simp only [smul_vec, mul_zero]
  exact tensor_monotone h hr hT h₀ hC (mul_ne_zero hp.ne' hq) h₁.1.2.2
    (mul_nonneg hp.le (le_of_lt hy)) (mul_le_mul_of_nonneg_left hyb hp.le) (abs_lt.mp h₁.1.2.1).2

omit h hr hT h₀ hC in
theorem limit_level (hρ : Tendsto (fun t : ℝ => tensor F ![0, t, t] 0 0) (𝓝[>] 0) (𝓝 ρ)) {t : ℝ}
    (ht : 0 < t) : M ![0, t, t] 0 0 = ρ := by
  have hs : Tendsto (fun n => τ n * t) U (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (hτ.eventually self_mem_nhdsWithin).mono
      fun n (hn : 0 < τ n) => mul_pos hn ht⟩
    simpa using (hτ.mono_right nhdsWithin_le_nhds).mul_const t
  refine tendsto_nhds_unique (hM ![0, t, t] 0 0) ((hρ.comp hs).congr fun n => ?_)
  rw [Function.comp_apply, smul_vec, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
