module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Positive

/-! Positivity of the plane symbol along one tangential axis, with its three
parts integrated separately over the normal momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Normal momentum `t` and tangential momentum `s` along one axis. -/
def line (s t : ℝ) : Momentum := Fin.cons t ![s,0]

theorem line_mem {s t : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi)
    (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : line s t ∈ interior zone \ {0} := by
  have hp : ![s,0] ∈ interior (cube 2) := by
    rw [interior_cube]
    intro i _
    fin_cases i
    · exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans hs.1,hs.2⟩
    · exact ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
  exact ⟨mem_interior_cons.mpr ⟨ht,hp⟩,fun h => hs.1.ne' (congrFun h 1)⟩

theorem momentumSq_line (s t : ℝ) : momentumSq (line s t) = s ^ 2 + t ^ 2 := by
  rw [line,momentumSq_cons]
  simp [add_comm]

theorem tendsto_line (q : ℝ) : Tendsto (fun s : ℝ => line s (s * q)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous fun s : ℝ => line s (s * q) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_id.mul continuous_const
      · exact continuous_id
      · exact continuous_const
    have h0 : line 0 (0 * q) = 0 := by
      funext i
      fin_cases i <;> simp [line]
    have h := hc.tendsto 0
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs h
    exact (ne_of_gt hs) (congrFun h 1)

theorem continuousOn_line {F : Momentum → ℂ} (hF : ContinuousOn F (interior zone \ {0}))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (fun t => F (line s t)) (Set.Ioo (-Real.pi) Real.pi) :=
  hF.comp (continuous_cons _).continuousOn fun _ ht => line_mem hs ht

theorem integrable_line {Φ : ℝ → ℂ} (hc : ContinuousOn Φ (Set.Ioo (-Real.pi) Real.pi)) {M : ℝ}
    (hM : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, ‖Φ t‖ ≤ M) :
    IntegrableOn Φ (Set.Icc (-Real.pi) Real.pi) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  exact Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) M
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hM))

theorem norm_weight (t : ℝ) : ‖(((1 + Real.cos t) / 2 : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [Real.neg_one_le_cos t])]
  linarith [Real.cos_le_one t]

/-- The positivity of the plane kernel along one tangential axis, with the
constant and the two normal averages separated. -/
theorem line_nonneg (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) {u : SpinSpace N}
    (hu : ⟪u,magnetization ν⟫_ℝ = 0) (r : ℝ) {F G : Momentum → ℂ}
    (hF : HasSymbol (twist β ν T T 0 0) (midpoint 0 0) F)
    (hG : HasSymbol (spinKernel ν u u) 0 G) {C D : ℝ}
    (hC : ∀ k ∈ zone, k ≠ 0 → ‖F k‖ ≤ C)
    (hD : ∀ k ∈ zone, k ≠ 0 → momentumSq k * ‖G k‖ ≤ D)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    0 ≤ (∫ t in Set.Icc (-Real.pi) Real.pi,
          (((1 + Real.cos t) / 2 : ℝ) : ℂ) * F (line s t)).re +
        2 * Real.pi * (contact β ν T T 1 * (1 - Real.cos s) / 2 -
          r * ⟪u,T (magnetization ν)⟫_ℝ) +
        (∫ t in Set.Icc (-Real.pi) Real.pi, ((r ^ 2 : ℝ) : ℂ) * G (line s t)).re := by
  have hp : ![s,0] ∈ interior (cube 2) :=
    (mem_interior_cons.mp (line_mem hs ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩).1).2
  have h0 : ![s,0] ≠ 0 := fun h => hs.1.ne' (congrFun h 0)
  have h := section_nonneg hr hg hT hu r hF hG hC hD hp h0
  let b : ℝ := contact β ν T T 1 * (1 - Real.cos s) / 2 - r * ⟪u,T (magnetization ν)⟫_ℝ
  have he (t : ℝ) : planeSymbol F G (fun i => contact β ν T T i.succ)
      (r * ⟪u,T (magnetization ν)⟫_ℝ) r (Fin.cons t ![s,0]) =
        (((1 + Real.cos t) / 2 : ℝ) : ℂ) * F (line s t) + (b : ℂ) +
          ((r ^ 2 : ℝ) : ℂ) * G (line s t) := by
    have hb : background (fun i => contact β ν T T i.succ) (r * ⟪u,T (magnetization ν)⟫_ℝ)
        (Fin.cons t ![s,0]) = b := by
      simp [background,b,Fin.sum_univ_two,Fin.cons_succ]
    rw [planeSymbol,hb]
    rfl
  have h1 : IntegrableOn (fun t => (((1 + Real.cos t) / 2 : ℝ) : ℂ) * F (line s t))
      (Set.Icc (-Real.pi) Real.pi) := by
    refine integrable_line (M := C) ((by fun_prop : Continuous fun t : ℝ =>
      (((1 + Real.cos t) / 2 : ℝ) : ℂ)).continuousOn.mul (continuousOn_line hF.2.1 hs))
      fun t ht => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_weight t)).trans
      (hC _ (interior_subset (line_mem hs ht).1) (line_mem hs ht).2)
  have h2 : IntegrableOn (fun t => ((r ^ 2 : ℝ) : ℂ) * G (line s t))
      (Set.Icc (-Real.pi) Real.pi) := by
    refine Integrable.const_mul (integrable_line (M := D / s ^ 2)
      (continuousOn_line hG.2.1 hs) fun t ht => ?_) _
    have hb := hD _ (interior_subset (line_mem hs ht).1) (line_mem hs ht).2
    rw [momentumSq_line] at hb
    rw [le_div_iff₀ (pow_pos hs.1 2)]
    have hn := mul_nonneg (sq_nonneg t) (norm_nonneg (G (line s t)))
    linarith only [hb,hn]
  have h3 : IntegrableOn (fun _ : ℝ => (b : ℂ)) (Set.Icc (-Real.pi) Real.pi) :=
    continuous_const.integrableOn_Icc
  have hi : (∫ _ in Set.Icc (-Real.pi) Real.pi, (b : ℂ)).re = 2 * Real.pi * b := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]),
      Complex.smul_re,Complex.ofReal_re,smul_eq_mul]
    ring
  simp only [he] at h
  have hj := (integral_add (h1.add h3) h2).trans (congrArg (· + _) (integral_add h1 h3))
  have hk := congrArg Complex.re hj
  rw [Complex.add_re,Complex.add_re,hi] at hk
  exact h.trans_eq hk

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
