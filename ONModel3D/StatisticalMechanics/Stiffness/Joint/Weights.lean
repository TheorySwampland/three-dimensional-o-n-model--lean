module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialCompare
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialCurrent

/-! Exponential means of a weighted sum of currents whose weights are approximated
by smooth tests in the square norm. This covers tests with a jump, such as the
gradient of a smooth function restricted to a half-space, and exact lattice
differences instead of derivatives, continuity/orbit-score.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {κ c m a V : ℝ}

/-- The weighted sum of currents over finitely many bonds. -/
def bondSum (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (P : Finset (Site × Fin 3))
    (b : Site × Fin 3 → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ p ∈ P, b p * current β T p.2 p.1 σ

theorem continuous_bondSum (P : Finset (Site × Fin 3)) (b : Site × Fin 3 → ℝ) :
    Continuous (bondSum (N := N) β T P b) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (Ward.continuous_current p.2 p.1)

/-- The scaled value of a vector test at a bond. -/
def bondWeight (r : Scale) (u : Fin 3 → RealTest) (p : Site × Fin 3) : ℝ :=
  r.val ^ (-(3:ℝ)/2) * u p.2 (bondPoint r p.2 p.1)

/-- The weights `b` on the bonds `P` are limits of smooth tests in the square norm,
and the limiting variances converge to `V`. The single weights tend to zero. -/
structure IsApproximable (κ c m a : ℝ) (P : Scale → Finset (Site × Fin 3))
    (b : Scale → Site × Fin 3 → ℝ) (V : ℝ) : Prop where
  small : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop, ∀ p ∈ P r, |b r p| ≤ δ
  bounded : ∃ B : ℝ, ∀ᶠ r in atTop, ∑ p ∈ P r, b r p ^ 2 ≤ B
  near : ∀ ε : ℝ, 0 < ε → ∃ u : Fin 3 → RealTest, Compact u ∧
    |covariance κ c m a (cur u) (cur u) - V| ≤ ε ∧ ∀ᶠ r in atTop,
      (∀ p, bondWeight r u p ≠ 0 → p ∈ P r) ∧ ∑ p ∈ P r, (b r p - bondWeight r u p)^2 ≤ ε

theorem bondSum_sub_currentField {P : Finset (Site × Fin 3)} (b : Site × Fin 3 → ℝ) {r : Scale}
    {u : Fin 3 → RealTest} (hP : ∀ p, bondWeight r u p ≠ 0 → p ∈ P) (σ : SpinConfiguration N) :
    bondSum β T P b σ - currentField β T r u σ = bondSum β T P (fun p => b p - bondWeight r u p) σ := by
  have hs := (Real.rpow_pos_of_pos r.property (-(3:ℝ)/2)).ne'
  rw [currentField_eq_sum (P := P) (fun x i h => hP (x,i) (mul_ne_zero hs h)) σ, bondSum, bondSum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [bondWeight, sub_mul]

/-- The exponential means of approximable weights are Gaussian in the limit. -/
theorem HasSystems.tendsto_exp_bondSum (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) {P : Scale → Finset (Site × Fin 3)}
    {b : Scale → Site × Fin 3 → ℝ} (hb : IsApproximable κ c m a P b V) (t : ℝ) :
    Tendsto (fun r => ∫ σ, Real.exp (t * bondSum β T (P r) (b r) σ) ∂ν.toMeasure) atTop
      (𝓝 (Real.exp (V * t^2 / 2))) := by
  obtain ⟨C, δ, hC, hδ, H⟩ := exists_current_exponential_bound hβ hν hT
  obtain ⟨B, hB⟩ := hb.bounded
  let A := Real.exp (C * ((2*t)^2 * B))
  let A' := Real.exp ((V + 1) * (2*t)^2 / 2) + 1
  let Q := Real.sqrt (2 * (A + A'))
  have hlim : Tendsto (fun ε : ℝ => |t| * (Real.sqrt (β * ‖T‖^2 * ε) * Q)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ε : ℝ => |t| * (Real.sqrt (β * ‖T‖^2 * ε) * Q) := by fun_prop
    simpa only [mul_zero, Real.sqrt_zero, zero_mul] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hvar : Continuous fun W : ℝ => Real.exp (W * t^2 / 2) := by fun_prop
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ρ, hρ, hW⟩ := Metric.continuousAt_iff.mp hvar.continuousAt (η / 3) (by positivity)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min ρ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hρ one_pos))
  obtain ⟨ε, h1, h2, h3⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < η / 3))).and
    (hpos.and hsmall)).exists
  obtain ⟨u, hu, hV, hn⟩ := hb.near ε h2
  have hc : Compact (cur u) := fun i => by
    cases i with
    | none => exact HasCompactSupport.zero
    | some i => exact hu i
  have hj (r) (σ) : jointField β T (magnetization ν) y r (cur u) σ = currentField β T r u σ := by
    have h0 : spinField (magnetization ν) y r (cur u none) σ = 0 := by
      rw [cur_none, spinField, map_zero, map_zero]
    rw [jointField, h0, add_zero]
    rfl
  have e1 := hS.tendsto_exp hβ hν hT ha hc t
  have e2 := hS.tendsto_exp hβ hν hT ha hc (2*t)
  simp only [hj] at e1 e2
  have e3 : Real.exp (covariance κ c m a (cur u) (cur u) * (2*t)^2 / 2) < A' := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt (lt_add_one _)
    have h4 := (abs_le.mp hV).2
    have h5 : ε < 1 := lt_of_lt_of_le h3 (min_le_right _ _)
    have h6 : covariance κ c m a (cur u) (cur u) ≤ V + 1 := by linarith only [h4, h5]
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (2*t))
    linarith only [h7]
  have hs : ∀ᶠ r in atTop, ∀ p ∈ P r, |2 * t * b r p| ≤ δ := by
    filter_upwards [hb.small (δ / (|2*t| + 1)) (by positivity)] with r hr p hp
    rw [abs_mul]
    have h4 := mul_le_mul_of_nonneg_left (hr p hp) (abs_nonneg (2*t))
    refine h4.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hδ, abs_nonneg (2*t)]
  filter_upwards [hn, hB, hs, e2.eventually (gt_mem_nhds e3),
    Metric.tendsto_nhds.mp e1 (η / 3) (by positivity)] with r hr hBr hsr h4 h5
  have k1 : ∫ σ, Real.exp (2 * t * bondSum β T (P r) (b r) σ) ∂ν.toMeasure ≤ A := by
    have h6 := H (P r) (fun p => 2 * t * b r p) hsr
    have h7 (σ : SpinConfiguration N) : ∑ p ∈ P r, 2 * t * b r p * current β T p.2 p.1 σ =
        2 * t * bondSum β T (P r) (b r) σ := by
      rw [bondSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
    simp only [h7, mul_pow, ← Finset.mul_sum] at h6
    refine h6.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC.le))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hBr (by positivity)
  have k2 : ∫ σ, (bondSum β T (P r) (b r) σ - currentField β T r u σ)^2 ∂ν.toMeasure ≤
      β * ‖T‖^2 * ε := by
    simp only [bondSum_sub_currentField (b r) hr.1]
    refine (Twist.integral_currents_sq_le hβ hν hT (P r) _).trans ?_
    exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
  have k3 := abs_integral_exp_sub_le (t := t) (continuous_bondSum (P r) (b r))
    (continuous_currentField r u) k2 k1 h4.le
  have k4 := hW (x := covariance κ c m a (cur u) (cur u)) (by
    rw [Real.dist_eq]
    exact hV.trans_lt (lt_of_lt_of_le h3 (min_le_left _ _)))
  rw [Real.dist_eq] at h5 k4 ⊢
  have k5 := k3.trans_lt h1
  refine (abs_sub_le _ (∫ σ, Real.exp (t * currentField β T r u σ) ∂ν.toMeasure) _).trans_lt ?_
  have k6 := (abs_sub_le (∫ σ, Real.exp (t * currentField β T r u σ) ∂ν.toMeasure)
    (Real.exp (covariance κ c m a (cur u) (cur u) * t^2 / 2)) (Real.exp (V * t^2 / 2)))
  linarith only [k4, k5, k6, h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
