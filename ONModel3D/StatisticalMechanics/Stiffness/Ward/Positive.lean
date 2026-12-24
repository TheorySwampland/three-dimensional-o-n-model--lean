module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Plane
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Section

/-! Reflection positivity at a fixed tangential momentum. The positive plane
kernel has a continuous normal average, which is therefore nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F G : Momentum → ℂ}

theorem continuous_background (c : Fin 2 → ℝ) (b : ℝ) : Continuous (background c b) := by
  unfold background
  fun_prop

theorem continuous_momentumSq : Continuous momentumSq := by
  unfold momentumSq
  fun_prop

theorem momentumSq_nonneg (k : Momentum) : 0 ≤ momentumSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuousOn_planeSymbol (hF : ContinuousOn F (interior zone \ {0}))
    (hG : ContinuousOn G (interior zone \ {0})) (c : Fin 2 → ℝ) (b r : ℝ) :
    ContinuousOn (planeSymbol F G c b r) (interior zone \ {0}) := by
  have h1 : Continuous fun k : Momentum => (((1 + Real.cos (k 0)) / 2 : ℝ) : ℂ) := by fun_prop
  exact ((h1.continuousOn.mul hF).add
    (Complex.continuous_ofReal.comp (continuous_background c b)).continuousOn).add
      (continuousOn_const.mul hG)

theorem bound_planeSymbol {C D : ℝ} (hF : ∀ k ∈ zone, k ≠ 0 → ‖F k‖ ≤ C)
    (hG : ∀ k ∈ zone, k ≠ 0 → momentumSq k * ‖G k‖ ≤ D) (c : Fin 2 → ℝ) (b r : ℝ) :
    ∃ M : ℝ, ∀ k ∈ zone, k ≠ 0 → momentumSq k * ‖planeSymbol F G c b r k‖ ≤ M := by
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact zone).exists_bound_of_continuousOn
    continuous_momentumSq.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact zone).exists_bound_of_continuousOn
    (continuous_momentumSq.mul (continuous_background c b)).continuousOn
  refine ⟨A * C + B + r ^ 2 * D,fun k hk h0 => ?_⟩
  have hn := momentumSq_nonneg k
  have hc : ‖(((1 + Real.cos (k 0)) / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [Real.neg_one_le_cos (k 0)])]
    linarith [Real.cos_le_one (k 0)]
  have h1 : momentumSq k * ‖(((1 + Real.cos (k 0)) / 2 : ℝ) : ℂ) * F k‖ ≤ A * C := by
    have ha := hA k hk
    rw [Real.norm_of_nonneg hn] at ha
    refine mul_le_mul ha ?_ (norm_nonneg _) (hn.trans ha)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hF k hk h0)
  have h2 : momentumSq k * ‖(background c b k : ℂ)‖ ≤ B := by
    have hb := hB k hk
    rwa [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hn,← Complex.norm_real] at hb
  have h3 : momentumSq k * ‖((r ^ 2 : ℝ) : ℂ) * G k‖ ≤ r ^ 2 * D := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg r),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hG k hk h0) (sq_nonneg r)
  refine (mul_le_mul_of_nonneg_left (norm_add₃_le) hn).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add h1 h2) h3

/-- Positivity of the normal average at a nonzero tangential momentum. -/
theorem section_nonneg (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) {u : SpinSpace N}
    (hu : ⟪u,magnetization ν⟫_ℝ = 0) (r : ℝ)
    (hF : HasSymbol (twist β ν T T 0 0) (midpoint 0 0) F)
    (hG : HasSymbol (spinKernel ν u u) 0 G) {C D : ℝ}
    (hC : ∀ k ∈ zone, k ≠ 0 → ‖F k‖ ≤ C)
    (hD : ∀ k ∈ zone, k ≠ 0 → momentumSq k * ‖G k‖ ≤ D)
    {p : Fin 2 → ℝ} (hp : p ∈ interior (cube 2)) (h0 : p ≠ 0) :
    0 ≤ (∫ t in Set.Icc (-Real.pi) Real.pi,
      planeSymbol F G (fun i => contact β ν T T i.succ)
        (r * ⟪u,T (magnetization ν)⟫_ℝ) r (Fin.cons t p)).re := by
  have hs := (reads_plane (β := β) (T := T) r hF hG hu).slice
  obtain ⟨M,hM⟩ := bound_planeSymbol hC hD (fun i => contact β ν T T i.succ)
    (r * ⟪u,T (magnetization ν)⟫_ℝ) r
  have hc := continuousAt_section (continuousOn_planeSymbol hF.2.1 hG.2.1
    (fun i => contact β ν T T i.succ) (r * ⟪u,T (magnetization ν)⟫_ℝ) r) hM hp h0
  have h := symbol_nonneg hs.integrable _ hs.value
    (planeKernel_nonneg hr hg hT u r) hp (continuousAt_const.mul hc)
  have he : (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [he,Complex.re_ofReal_mul] at h
  exact nonneg_of_mul_nonneg_right h (inv_pos.mpr Real.two_pi_pos)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
