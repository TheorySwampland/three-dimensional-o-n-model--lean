module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Interior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary

/-! Transfer of a periodic exponential bound to a stationary Gibbs law,
continuity/marginal.md, lines 7–25. The fixed positive parameter is
included in the local reading. Only translates fully inside the
comparison window enter Jensen's inequality. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Topology Classical

variable {N : ℕ+} {β C : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {S : Finset Site} {F : SpinConfiguration N → ℝ}

theorem interior_integral_le_of_torus_exponential {T : Type} [AddCommGroup T] [Fintype T]
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hc : Continuous F)
    (hd : DependsOn F (S : Set Site)) (hn : ∀ σ, 0 ≤ F σ)
    (π : Site →+ T) (U : Finset Site) (r : ℕ)
    (hi : ∀ x ∈ U, ∀ y ∈ S, x + y ∈ box (r + 1))
    (hu : Set.InjOn π (U : Set Site))
    (hp : Set.InjOn π (neighborhood (box (r + 1)) : Set Site))
    (h : (∫ η, Real.exp (∑ x, F (extendPeriod π (torusShift x η)))
      ∂(torusLaw N β π).toMeasure) ≤ Real.exp (Fintype.card T * C)) :
    (U.card : ℝ) * (∫ σ, F σ ∂μ.toMeasure) ≤
      248 * |β| * ((box (r + 1) \ box r).card : ℝ) + Fintype.card T * C := by
  let D (σ : SpinConfiguration N) := ∑ x ∈ U, F (shift x σ)
  have hshift (x : Site) : Continuous (fun σ => F (shift x σ)) := hc.comp (continuous_shift x)
  have hD : Continuous D := continuous_finsetSum U fun x _ => hshift x
  have hloc : DependsOn (fun σ => Real.exp (D σ)) (box (r + 1) : Set Site) := by
    intro σ τ he
    refine congrArg Real.exp (Finset.sum_congr rfl fun x hx => ?_)
    exact hd fun y hy => he _ (hi x hx y hy)
  have he (x : Site) : (∫ σ, F (shift x σ) ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
    rw [← integral_translate x μ hc, (translationInvariant_iff μ).mp ht]
  have hm : (∫ σ, D σ ∂μ.toMeasure) = U.card * ∫ σ, F σ ∂μ.toMeasure := by
    unfold D
    rw [integral_finsetSum _ fun x _ => (hshift x).integrable_of_hasCompactSupport
      (.of_compactSpace _)]
    simp only [he, Finset.sum_const, nsmul_eq_mul]
  have hper : (∫ σ, Real.exp (D σ) ∂(torusState N β π).toMeasure) ≤
      Real.exp (Fintype.card T * C) := by
    rw [torusState, integral_periodLaw π _ hD.rexp]
    have htotal : Continuous (fun η : PeriodicConfig N T =>
        Real.exp (∑ x, F (extendPeriod π (torusShift x η)))) :=
      (continuous_finsetSum _ fun x _ =>
        hc.comp ((continuous_extendPeriod N π).comp (continuous_torusShift N x))).rexp
    refine le_trans (integral_mono
      ((hD.rexp.comp (continuous_extendPeriod N π)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (htotal.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_) h
    intro η
    apply Real.exp_le_exp.mpr
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (U.image π))
      (fun _ _ _ => hn _))
    rw [Finset.sum_image hu]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => congrArg F (shift_extendPeriod π x η))
  have hb := Infrared.integral_le_torus hg r hp hD.rexp (fun _ => (Real.exp_pos _).le) hloc
  have hi' : Integrable (fun σ => Real.exp (D σ)) μ.toMeasure :=
    hD.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← hm]
  refine (integral_le_logTilt μ.toMeasure hD).trans ?_
  rw [Length.logTilt, Real.log_le_iff_le_exp (integral_exp_pos hi'), Real.exp_add]
  exact hb.trans (mul_le_mul_of_nonneg_left hper (Real.exp_pos _).le)

theorem integral_le_of_torus_exponential (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hc : Continuous F) (hd : DependsOn F (S : Set Site)) (hn : ∀ σ, 0 ≤ F σ) (hC : 0 ≤ C)
    (h : ∀ᶠ k in atTop, (∫ η, Real.exp (∑ x, F (extendPeriod (dyadicProjection k)
        (torusShift x η))) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Real.exp ((Fintype.card (DyadicTorus k) : ℝ) * C)) :
    (∫ σ, F σ ∂μ.toMeasure) ≤ 8 * C := by
  have hl := ((tendsto_shell_density.const_mul (248 * |β|)).add_const C).const_mul 8
  rw [mul_zero, zero_add] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [h, eventually_interior S, eventually_injOn_interior, eventually_injOn_chart]
    with k hk hi hu hp
  have hb := interior_integral_le_of_torus_exponential ht hg hc hd hn
    (dyadicProjection k) (box (2 ^ k)) (chartRadius k) hi hu hp hk
  let d := ((box (chartRadius k + 1) \ box (chartRadius k)).card : ℝ)
  let m := (Fintype.card (DyadicTorus k) : ℝ)
  let n := ((box (2 ^ k)).card : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hmn : m ≤ 8 * n := card_interior k
  have hn' : 0 < n := pos_of_mul_pos_right (hm.trans_le hmn) (by norm_num)
  have hd' : 0 ≤ d := Nat.cast_nonneg _
  apply le_of_mul_le_mul_left _ hn'
  refine hb.trans ?_
  calc
    248 * |β| * d + m * C = m * (248 * |β| * (d / m) + C) := by field_simp
    _ ≤ 8 * n * (248 * |β| * (d / m) + C) :=
      mul_le_mul_of_nonneg_right hmn (by positivity)
    _ = n * (8 * (248 * |β| * (d / m) + C)) := by rw [mul_comm 8 n, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
