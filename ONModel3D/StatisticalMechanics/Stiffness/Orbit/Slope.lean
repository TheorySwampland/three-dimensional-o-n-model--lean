module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Score
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Smooth

/-! The derivative of a conditional mean along a one-parameter group, as a
conditional covariance with the first variation of the half energy. The change
over a finite time is linear up to a quadratic error with a uniform mean,
continuity/orbit-score.md, section 4, (11) and (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W D D₁ D₂ : Ω → ℝ} {C K : ℝ}


variable (m ν) in
/-- The derivative of the conditional mean of `D`, where `D₁` is the slope of
`D` and `X` the slope of the half energy. -/
def condSlope (X D D₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  cond m ν (fun σ => D₁ σ + D σ * X σ) ω - cond m ν D ω * cond m ν X ω

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem condSlope_self (X Y : Ω → ℝ) : condSlope m ν X X Y = dispersion m ν X Y := by
  funext ω
  rw [condSlope, dispersion, sq]

variable (m ν) in
/-- The bound of the second derivative at times up to one. -/
def remainder (C K : ℝ) (X D : Ω → ℝ) (ω : Ω) : ℝ :=
  ((1 + C) * Real.exp (3 * C) + 2) * cond m ν (majorant K X D) ω + 2 * envelope m ν C X 1 ω ^ 2

/-- The conditional mean after a turn, compared with a linear function of time. -/
theorem abs_expansion (h : IsRegular T E X Y W C) (hD : IsSmooth T D D₁ D₂ K) {r : ℝ}
    (hr : |r| ≤ K) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ω : Ω) :
    |ctilt m ν T E D t ω - (cond m ν D ω + t * r) * ctilt m ν T E (fun _ => 1) t ω -
      t * (condSlope m ν X D D₁ ω - r)| ≤ remainder m ν C K X D ω * t ^ 2 := by
  have hDc := hD.first.base
  have hXc := h.first.slope
  have hK : 0 ≤ K := (abs_nonneg r).trans hr
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.bound_second ω)
  let q (F : Ω → ℝ) (t : ℝ) := ctilt m ν T E F t ω
  let P := cond m ν D ω
  let A := fun σ => D₁ σ + D σ * X σ
  let B := fun σ => D₂ σ + (D₁ σ * X σ + D σ * Y σ) + (D₁ σ + D σ * X σ) * X σ
  let Z := fun σ => Y σ + X σ * X σ
  have d0 (t : ℝ) : HasDerivAt (q D) (q A t) t := Turn.hasDerivAt_tilt hD.first h.first t
  have d1 (t : ℝ) : HasDerivAt (q A) (q B t) t :=
    Turn.hasDerivAt_tilt (hD.second.add (hD.first.mul h.second)) h.first t
  have e0 (t : ℝ) : HasDerivAt (q fun _ => 1) (q X t) t := h.hasDerivAt_zero t
  have e1 (t : ℝ) : HasDerivAt (q X) (q Z t) t := h.hasDerivAt_one t
  have z (F : Ω → ℝ) : q F 0 = cond m ν F ω := Turn.tilt_zero
  have z0 : q (fun _ => 1) 0 = 1 := by rw [z]; simp [cond]
  let S := condSlope m ν X D D₁ ω - r
  let f1 (t : ℝ) := q A t - (r * q (fun _ => 1) t + (P + t * r) * q X t)
  let f2 (t : ℝ) := q B t - (2 * r * q X t + (P + t * r) * q Z t)
  have hS : f1 0 = S := by
    simp only [f1, z0, z, S, condSlope, P, A]
    ring
  have g0 (t : ℝ) : HasDerivAt (fun t => q D t - (P + t * r) * q (fun _ => 1) t - t * S) (f1 t - S) t := by
    refine (((d0 t).sub ((((hasDerivAt_id t).mul_const r).const_add P).mul (e0 t))).sub
      ((hasDerivAt_id t).mul_const S)).congr_deriv ?_
    simp only [f1, id]
    ring
  have g1 (t : ℝ) : HasDerivAt (fun t => f1 t - S) (f2 t) t := by
    refine (((d1 t).sub (((e0 t).const_mul r).add
      ((((hasDerivAt_id t).mul_const r).const_add P).mul (e1 t)))).sub_const S).congr_deriv ?_
    simp only [f2, id]
    ring
  have hmaj : Continuous (majorant K X D) := by unfold majorant; fun_prop
  let J := cond m ν (majorant K X D) ω
  let Θ := envelope m ν C X 1 ω
  have hΘ : 1 ≤ Θ := h.one_le_envelope 1 ω
  have hPJ : (|P| + K) ^ 2 ≤ J := by
    have h1 : Integrable (fun σ => |D σ| + K) (condExpKernel ν m ω) :=
      Turn.integrable_continuous (by fun_prop)
    have h2 : |P| + K ≤ ∫ σ, (|D σ| + K) ∂condExpKernel ν m ω := by
      rw [integral_add (Turn.integrable_continuous (by fun_prop)) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      gcongr
      exact abs_integral_le_integral_abs
    have h3 : Integrable (fun σ => (|D σ| + K) ^ 2) (condExpKernel ν m ω) :=
      Turn.integrable_continuous (by fun_prop)
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans ((IsRegular.integral_pow_le even_two h1
      h3).trans ?_)
    refine integral_mono h3 (Turn.integrable_continuous hmaj) fun σ => ?_
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  have hqB (t : ℝ) (ht : |t| ≤ 1) : |q B t| ≤ (1 + C) * Real.exp (3 * C) * J := by
    simp only [J, cond]
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun σ => B (T.move t σ) *
      Real.exp (E (T.move t σ) - E σ)) (Turn.integrable_continuous (continuous_const.mul hmaj))
      (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs]
    exact second_weight_le h hD ht σ
  have hqF (F : Ω → ℝ) (hF : ∀ σ, |F σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|)) {t : ℝ}
      (ht : |t| ≤ 1) : |q F t| ≤ Θ := h.abs_ctilt_le hF (by simpa using ht) ω
  have hJ : 0 ≤ J := (sq_nonneg _).trans hPJ
  have hrem : remainder m ν C K X D ω = ((1 + C) * Real.exp (3 * C) + 2) * J + 2 * Θ ^ 2 := rfl
  have hR : 0 ≤ remainder m ν C K X D ω := by rw [hrem]; positivity
  have b2 (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : |f2 t| ≤ remainder m ν C K X D ω * t ^ 0 := by
    have ha : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
    have h1 := hqB t ha
    have h2 := hqF X (fun σ => (h.growth (Ω := Ω) σ).2.1) ha
    have h3 := hqF Z (fun σ => (h.growth (Ω := Ω) σ).2.2.1) ha
    have h4 : |2 * r * q X t| ≤ J + Θ ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      have h5 : 2 * |r| * |q X t| ≤ 2 * K * Θ := by gcongr
      have h6 : K ^ 2 ≤ J := le_trans (pow_le_pow_left₀ hK (by linarith [abs_nonneg P]) 2) hPJ
      nlinarith [sq_nonneg (K - Θ)]
    have h7 : |(P + t * r) * q Z t| ≤ J + Θ ^ 2 := by
      rw [abs_mul]
      have h8 : |P + t * r| ≤ |P| + K := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]
        exact (mul_le_mul ha hr (abs_nonneg _) zero_le_one).trans (one_mul K).le
      have h9 : |P + t * r| * |q Z t| ≤ (|P| + K) * Θ := by gcongr
      nlinarith [sq_nonneg (|P| + K - Θ), sq_nonneg (|P| + K + Θ)]
    rw [pow_zero, mul_one, hrem]
    refine (abs_sub _ _).trans ?_
    have h10 := abs_add_le (2 * r * q X t) ((P + t * r) * q Z t)
    linarith
  have b1 := fun t ht ht1 => abs_le_of_deriv (n := 0) (t := t) g1 (by rw [hS, sub_self]) hR b2 ht ht1
  exact abs_le_of_deriv (n := 1) g0 (by simp [z0, z, P]) hR b1 ht ht1

/-- The slope is read from the conditional mean after a turn. -/
theorem slope_expansion (h : IsRegular T E X Y W C) (hD : IsSmooth T D D₁ D₂ K) {r : ℝ}
    (hr : |r| ≤ K) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ω : Ω) :
    t * |condSlope m ν X D D₁ ω - r| ≤
      |ctilt m ν T E D t ω - (cond m ν D ω + t * r) * ctilt m ν T E (fun _ => 1) t ω| +
        remainder m ν C K X D ω * t ^ 2 := by
  have h1 := abs_expansion (m := m) (ν := ν) h hD hr ht ht1 ω
  have h2 := abs_sub_abs_le_abs_sub (t * (condSlope m ν X D D₁ ω - r))
    (ctilt m ν T E D t ω - (cond m ν D ω + t * r) * ctilt m ν T E (fun _ => 1) t ω)
  rw [abs_sub_comm (t * (condSlope m ν X D D₁ ω - r)), abs_mul, abs_of_nonneg ht] at h2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
