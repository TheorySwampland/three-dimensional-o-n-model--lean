module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Volume
import Mathlib.Tactic.Ring

/-! The law of the table has a bounded density with respect to the uniform law
on the cube, moderate.md, section 四. The projection of a uniform spin is uniform on the unit
ball, and the angles in the plane integrate to a bounded positive factor. The magnetization
at positive radii gives a continuous positive lower bound inside the balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Plane (radius place energy magnet)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h s : I → ℝ}

/-- The weight of a table, averaged over the angles in the plane. -/
def bulk (hab : a ≠ b) (H : (I → Spin N) → ℝ) (z : Table I (Residual a b)) : ℝ :=
  ∫ x, Real.exp (H (place hab (lift hab z) x)) ∂XY.product I

omit [DecidableEq I] in
theorem continuous_bulk (hab : a ≠ b) {H : (I → Spin N) → ℝ} (hH : Continuous H) :
    Continuous (bulk hab H) :=
  (Large.Plane.continuous_integral (G := fun σ x => Real.exp (H (place hab σ x)))
    (hH.comp (Large.Plane.continuous_place hab)).rexp).comp (continuous_lift hab)

omit [DecidableEq I] in
theorem bulk_bounds (hab : a ≠ b) {H : (I → Spin N) → ℝ} (hH : Continuous H) {M : ℝ}
    (hM : ∀ σ, |H σ| ≤ M) (z : Table I (Residual a b)) :
    Real.exp (-M) ≤ bulk hab H z ∧ bulk hab H z ≤ Real.exp M := by
  have hi : Integrable (fun x => Real.exp (H (place hab (lift hab z) x))) (XY.product I) :=
    Record.integrable_continuous ((hH.comp (Large.Plane.continuous_place hab)).comp
      (continuous_const.prodMk continuous_id)).rexp
  have h1 := integral_mono (integrable_const (Real.exp (-M))) hi fun x =>
    Real.exp_le_exp.mpr (abs_le.mp (hM _)).1
  have h2 := integral_mono hi (integrable_const (Real.exp M)) fun x =>
    Real.exp_le_exp.mpr (abs_le.mp (hM _)).2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- The angles in the plane integrate to the weight of the table. -/
theorem integral_bulk (hab : a ≠ b) {H : (I → Spin N) → ℝ} (hH : Continuous H)
    {g : Table I (Residual a b) → ℝ} (hg : Tame g) :
    ∫ σ, g (outer a b σ) * Real.exp (H σ) ∂prior I N =
      ∫ σ, g (outer a b σ) * bulk hab H (outer a b σ) ∂prior I N := by
  have hc := (calm_outer hg).mul (calm_continuous hH.rexp)
  obtain ⟨K, hK⟩ := hc.bounded
  rw [Record.integral_graft hab Finset.univ hc.measurable hK]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have hp (η : I → Spin N) (x : I → Circle) :
      graft hab Finset.univ σ η x = place hab (lift hab (outer a b σ)) x := by
    funext i
    simp only [graft, Finset.mem_univ, ite_true, place, spinProj_lift_outer]
  have ho (η : I → Spin N) (x : I → Circle) :
      g (outer a b (graft hab Finset.univ σ η x)) = g (outer a b σ) :=
    (known_outer g).graft hab σ η x
  simp only [ho]
  rw [integral_const_mul]
  refine congrArg _ ?_
  simp only [hp]
  rw [integral_fun_snd fun x => Real.exp (H (place hab (lift hab (outer a b σ)) x)),
    probReal_univ, one_smul, bulk]

/-- The law of the outer coordinates in terms of their law for independent spins. -/
theorem law_outer (hab : a ≠ b) {H : (I → Spin N) → ℝ} (hH : Continuous H) :
    (Record.law H).map (outer a b) = ((prior I N).map (outer a b)).withDensity
      fun z => ENNReal.ofReal (bulk hab H z / partition H) := by
  have hm : Measurable (outer (I := I) a b) := (continuous_outer a b).measurable
  have hb := continuous_bulk hab hH
  have hZ := LeeYang.partition_pos hH
  refine Measure.ext fun A hA => ?_
  have hi : Continuous fun σ => bulk hab H (outer a b σ) / partition H :=
    (hb.comp (continuous_outer a b)).div_const _
  have h1 : ∫ σ in outer a b ⁻¹' A, Real.exp (H σ) ∂prior I N =
      ∫ σ in outer a b ⁻¹' A, bulk hab H (outer a b σ) ∂prior I N := by
    have hg : Tame (A.indicator fun _ : Table I (Residual a b) => (1 : ℝ)) :=
      ⟨measurable_const.indicator hA, 1, fun z _ => by
        by_cases hz : z ∈ A <;> simp [hz]⟩
    have h2 := integral_bulk hab hH hg
    rw [← integral_indicator (hm hA), ← integral_indicator (hm hA)]
    refine Eq.trans (congrArg (integral _) (funext fun σ => ?_)) (h2.trans
      (congrArg (integral _) (funext fun σ => ?_)))
    all_goals by_cases hz : outer a b σ ∈ A <;> simp [hz]
  rw [Measure.map_apply hm hA, Record.law, tilted_apply' _ _ (hm hA), withDensity_apply _ hA,
    setLIntegral_map hA (hb.div_const _).measurable.ennreal_ofReal hm]
  change (∫⁻ σ in outer a b ⁻¹' A, ENNReal.ofReal (Real.exp (H σ) / partition H) ∂prior I N) = _
  rw [← ofReal_integral_eq_lintegral_ofReal
      (Record.integrable_continuous (hH.rexp.div_const _)).restrict
      (ae_of_all _ fun σ => div_nonneg (Real.exp_nonneg _) hZ.le),
    ← ofReal_integral_eq_lintegral_ofReal (Record.integrable_continuous hi).restrict
      (ae_of_all _ fun σ => div_nonneg (integral_nonneg fun x => Real.exp_nonneg _) hZ.le),
    integral_div, integral_div, h1]

/-- The density of the law of the outer coordinates with respect to the uniform law. -/
theorem law_density (hab : a ≠ b) {H : (I → Spin N) → ℝ} (hH : Continuous H) :
    ∃ c : ℝ, 0 < c ∧ (Record.law H).map (outer a b) = (base I (Residual a b)).withDensity
      fun z => ENNReal.ofReal
        ({z | Inside z}.indicator (fun z => c * (bulk hab H z / partition H)) z) := by
  obtain ⟨c, hc0, hc1, hc⟩ := map_outer (I := I) hab
  have hC : 0 < c.toReal := ENNReal.toReal_pos hc0 hc1
  have hK := continuous_bulk hab hH
  have h1 : (fun z => ENNReal.ofReal ({z | Inside z}.indicator
      (fun z => c.toReal * (bulk hab H z / partition H)) z)) =
      {z : Table I (Residual a b) | Inside z}.indicator
        (c • fun z => ENNReal.ofReal (bulk hab H z / partition H)) := by
    funext z
    by_cases hz : z ∈ {z : Table I (Residual a b) | Inside z}
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_toReal hc1, Pi.smul_apply, smul_eq_mul]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  refine ⟨c.toReal, hC, ?_⟩
  rw [h1, withDensity_indicator (measurable_inside _ _),
    withDensity_smul _ (hK.div_const _).measurable.ennreal_ofReal, law_outer hab hH, hc,
    withDensity_smul_measure]

omit [DecidableEq I] in
/-- A density bounded below inside the balls and a positive continuous reading give a
continuous floor. The product of the radii vanishes outside the balls. -/
theorem density_floor (hab : a ≠ b) {D : Data I (Residual a b)}
    {r : Table I (Residual a b) → ℝ} {l K : ℝ} (hl : 0 < l) (hr : Measurable r)
    (hlr : ∀ z, l ≤ r z) (hrK : ∀ z, r z ≤ K)
    (hD : D.law = (base I (Residual a b)).withDensity
      fun z => ENNReal.ofReal ({z | Inside z}.indicator r z))
    {m : I → (I → Spin N) → ℝ} (hmc : ∀ i, Continuous (m i))
    (hmD : ∀ i z, D.mag i z = m i (lift hab z)) (h0 : ∀ i σ, 0 ≤ m i σ)
    (hm : ∀ (σ : I → Spin N) i, (∀ j, 0 < radius a b (σ j)) → 0 < m i σ) :
    ∃ ρ floor, Density D ρ floor := by
  have hr0 (z : Table I (Residual a b)) : 0 ≤ r z := hl.le.trans (hlr z)
  have hR (z : Table I (Residual a b)) : 0 ≤ ∏ j, radius a b (lift hab z j) :=
    Finset.prod_nonneg fun j _ => Large.Plane.radius_nonneg _
  have hR1 (z : Table I (Residual a b)) : ∏ j, radius a b (lift hab z j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => Large.Plane.radius_nonneg _)
      fun j _ => Large.Plane.radius_le_one _
  refine ⟨{z | Inside z}.indicator r,
    fun i z => l * (∏ j, radius a b (lift hab z j)) * m i (lift hab z), {
      measurable := hr.indicator (measurable_inside _ _)
      nonneg := Set.indicator_nonneg fun z _ => hr0 z
      bounded := ⟨K, fun z => (Set.indicator_le_self' (fun _ _ => hr0 z) z).trans (hrK z)⟩
      law_eq := hD
      inside := fun z hz => Set.mem_of_indicator_ne_zero hz
      continuous_floor := fun i => ?_
      floor_nonneg := fun i z => mul_nonneg (mul_nonneg hl.le (hR z)) (h0 i _)
      floor_le := fun i z => ?_
      floor_pos := fun i z hz => ?_ }⟩
  · exact (continuous_const.mul (continuous_finsetProd _ fun j _ =>
      (Large.Plane.continuous_radius a b).comp ((continuous_apply j).comp
        (continuous_lift hab)))).mul ((hmc i).comp (continuous_lift hab))
  · rw [hmD]
    refine mul_le_mul_of_nonneg_right ?_ (h0 i _)
    by_cases hz : z ∈ {z : Table I (Residual a b) | Inside z}
    · rw [Set.indicator_of_mem hz]
      exact (mul_le_of_le_one_right hl.le (hR1 z)).trans (hlr z)
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨j, hj⟩ := not_forall.mp hz
      rw [Finset.prod_eq_zero (Finset.mem_univ j) ((radius_lift hab z j).trans
        (discRadius_ball_zero (not_lt.mp hj))), mul_zero]
  · have hp (j : I) : 0 < radius a b (lift hab z j) := by
      rw [radius_lift]
      exact discRadius_ball_pos (hz j)
    exact mul_pos (mul_pos hl (Finset.prod_pos fun j _ => hp j)) (hm _ i hp)

/-- The law of the table has a density with a positive lower bound for its product with
every magnetization. -/
theorem exists_density (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hm : ∀ (σ : I → Spin N) i, (∀ j, 0 < radius a b (σ j)) → 0 < magnet a b u v J h σ i) :
    ∃ ρ floor, Density (model hab u v J h s) ρ floor := by
  have hH := Large.Plane.continuous_energy (a := a) (u := u) (v := v) (J := J) (h := h)
    (continuous_easing a b s)
  obtain ⟨M, hM⟩ := Record.exists_bound hH
  obtain ⟨c, hc, hD⟩ := law_density hab hH
  have hZ := LeeYang.partition_pos hH
  have hb := bulk_bounds hab hH hM
  exact density_floor hab (mul_pos hc (div_pos (Real.exp_pos (-M)) hZ))
    (continuous_const.mul ((continuous_bulk hab hH).div_const _)).measurable
    (fun z => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb z).1 hZ.le) hc.le)
    (fun z => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb z).2 hZ.le) hc.le)
    hD (fun i => continuous_magnet i) (fun _ _ => rfl)
    (fun i σ => Large.Plane.magnet_nonneg hJ hh σ i) hm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
