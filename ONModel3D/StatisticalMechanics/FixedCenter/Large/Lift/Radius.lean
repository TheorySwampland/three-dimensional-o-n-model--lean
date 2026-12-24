module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Keep
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Coefficient
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Insertion

/-! The circle partition function cancels in the mean of the conditional
second moment. What is left increases in every radius, so the radii near a
site can be kept away from zero one after another,
uniform-phase-diagram/arm/lift.md, lines 84–103. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection hiding radius charge average
open Plane (radius radius_nonneg radius_le_one coupling coupling_nonneg charge visibleExchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {S : Finset I} {d : ℕ} {k K : ℝ}

/-- The conditional second moment times the circle partition function. -/
def numer (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (i : I) (σ : I → Spin N) : ℝ :=
  radius a b (σ i) ^ 2 * XY.coefficient (charge u v) (coupling a b u v J h σ)
    (XY.evaluation i * XY.evaluation i)

theorem numer_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (i : I) (σ : I → Spin N) :
    0 ≤ numer a b u v J h i σ :=
  mul_nonneg (sq_nonneg _) (XY.coefficient_nonneg _ (coupling_nonneg u v hJ hh σ) _)

theorem numer_mono (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (i : I) {σ τ : I → Spin N}
    (hr : ∀ j, radius a b (σ j) ≤ radius a b (τ j)) :
    numer a b u v J h i σ ≤ numer a b u v J h i τ := by
  refine mul_le_mul (pow_le_pow_left₀ (radius_nonneg _) (hr i) 2)
    (coefficient_mono _ (coupling_nonneg u v hJ hh σ) (fun e => ?_) _)
    (XY.coefficient_nonneg _ (coupling_nonneg u v hJ hh σ) _) (sq_nonneg _)
  cases e with
  | inl e =>
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hr _) (hr _) (radius_nonneg _) (radius_nonneg _)) (hJ e)
  | inr j => exact mul_le_mul_of_nonneg_left (hr j) (hh j)

theorem continuous_numer (i : I) : Continuous (numer (N := N) a b u v J h i) := by
  refine (((Plane.continuous_radius a b).comp (continuous_apply i)).pow 2).mul ?_
  exact Plane.continuous_integral (G := fun σ x => XY.re (x i * x i) *
    XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x)
      (((Plane.continuous_re_mul i i).comp continuous_snd).mul Plane.continuous_weight)

omit [Fintype I] in
theorem continuous_visible : Continuous (visibleExchange (N := N) a b u v J) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_subtypeVal.comp ((continuous_spinProj a b).comp (continuous_apply (u e)))).inner
      (𝕜 := ℝ) (continuous_subtypeVal.comp ((continuous_spinProj a b).comp
        (continuous_apply (v e)))))

/-- The average over the hidden angles of the second moment. -/
theorem average_pairing (hab : a ≠ b) (i : I) (σ : I → Spin N) :
    Projection.average hab (evC (pairing a b i i) * Projection.weight (act a u v J h 0)) σ =
      Real.exp (visibleExchange a b u v J σ) * numer a b u v J h i σ := by
  have hw (x : I → Circle) : Real.exp (ev (act a u v J h 0) (Plane.place hab σ x)) =
      Real.exp (visibleExchange a b u v J σ) *
        XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x := by
    rw [ev_act, Plane.exp_energy_place hab (visible_ev hab (zero_mem _)), ev_zero, add_zero]
  have hp (x : I → Circle) : ev (pairing a b i i) (Plane.place hab σ x) =
      radius a b (σ i) ^ 2 * XY.re (x i * x i) := by
    rw [pairing, ev_sub, ev_mul, ev_mul]
    simp only [ev_X, Plane.place_first, Plane.place_second]
    rw [XY.real_mul]
    ring
  have he (x : I → Circle) : (evC (pairing a b i i) * Projection.weight (act a u v J h 0))
      (Plane.place hab σ x) = Real.exp (visibleExchange a b u v J σ) * (radius a b (σ i) ^ 2 *
        (XY.re (x i * x i) * XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x)) := by
    change ev (pairing a b i i) (Plane.place hab σ x) *
      Real.exp (ev (act a u v J h 0) (Plane.place hab σ x)) = _
    rw [hw, hp]
    ring
  simp only [Projection.average, he, integral_const_mul]
  rfl

/-- The mean of the conditional second moment against a visible reading. -/
theorem mass_split (hab : a ≠ b) (i : I) {G : C(I → Spin N, ℝ)} (hG : Plane.Visible hab G) :
    mass (act a u v J h 0) (G * splitC hab (act a u v J h 0) i i) =
      ∫ σ, G σ * (numer a b u v J h i σ * Real.exp (visibleExchange a b u v J σ)) ∂prior I N := by
  let S := act a u v J h 0
  have h1 : mass S (G * splitC hab S i i) = mass S (G * evC (pairing a b i i)) :=
    integral_condition hab S hG _
  refine h1.trans ?_
  have h2 := integral_mul_average hab hG G.continuous
    (evC (pairing a b i i) * Projection.weight S).continuous
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun σ => mul_assoc _ _ _)
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [average_pairing hab i σ, mul_comm (Real.exp _)]

omit [Fintype I] in
theorem cutoff_visible (hab : a ≠ b) (T : Finset I) :
    Plane.Visible hab (cutoff a b T : C(I → Spin N, ℝ)) := fun σ x =>
  Finset.prod_congr rfl fun j _ => by rw [Plane.radius_place]

omit [Fintype I] in
theorem cutoff_mono (T : Finset I) {σ τ : I → Spin N}
    (hr : ∀ j, radius a b (σ j) ≤ radius a b (τ j)) : cutoff a b T σ ≤ cutoff a b T τ :=
  Finset.prod_le_prod₀ (fun _ _ => ramp_nonneg _) fun j _ => ramp_mono (hr j)

variable [DecidableEq I]

omit [Fintype I] in
/-- One spin changes the visible exchange by at most twice the strength at its site. -/
theorem visible_update (hJ : ∀ e, 0 ≤ J e) (σ : I → Spin N) (j : I) (s t : Spin N) :
    visibleExchange a b u v J (Function.update σ j s) ≤
      2 * ∑ e ∈ star u v J j, J e + visibleExchange a b u v J (Function.update σ j t) := by
  have hn (s : Spin N) : ‖(spinProj a b s).val‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (spinProj a b s).2
  have hb (s t : Spin N) : |⟪(spinProj a b s).val, (spinProj a b t).val⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans (hn _))
  rw [← sub_le_iff_le_add, visibleExchange, visibleExchange, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (star u v J j)) fun e _ he => ?_]
  · refine Finset.sum_le_sum fun e _ => ?_
    have h1 := (abs_le.mp (hb (Function.update σ j s (u e)) (Function.update σ j s (v e)))).2
    have h2 := (abs_le.mp (hb (Function.update σ j t (u e)) (Function.update σ j t (v e)))).1
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left (by linarith only [h1, h2] : _ ≤ (2 : ℝ)) (hJ e)).trans_eq ?_
    ring
  · by_cases h0 : J e = 0
    · rw [h0, zero_mul, zero_mul, sub_zero]
    · have h1 : ¬(u e = j ∨ v e = j) := fun h1 => he (mem_star.mpr ⟨h0, h1⟩)
      push Not at h1
      simp only [Function.update_of_ne h1.1, Function.update_of_ne h1.2, sub_self]

/-- Keep the radii in a set of sites. -/
theorem integral_cutoff_ge (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (i : I) {p L : ℝ}
    (hp0 : 0 < p) (hp : p ≤ ∫ s, ramp (radius a b s) ∂sphereLaw N) (T : Finset I)
    (hT : ∀ j ∈ T, ∑ e ∈ star u v J j, J e ≤ L) :
    (p / Real.exp (2 * L)) ^ T.card *
        ∫ σ, numer a b u v J h i σ * Real.exp (visibleExchange a b u v J σ) ∂prior I N ≤
      ∫ σ, cutoff a b T σ * (numer a b u v J h i σ * Real.exp (visibleExchange a b u v J σ))
        ∂prior I N := by
  have hi (F : (I → Spin N) → ℝ) (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := continuous_numer (N := N) (a := a) (b := b) (u := u) (v := v) (J := J) (h := h) i
  have hv := continuous_visible (N := N) (a := a) (b := b) (u := u) (v := v) (J := J)
  have hr := Plane.continuous_radius a b
  induction T using Finset.induction_on with
  | empty => simp [cutoff_apply]
  | insert j T hj ih =>
    have ih := ih fun l hl => hT l (Finset.mem_insert_of_mem hl)
    let G (σ : I → Spin N) := cutoff a b T σ * numer a b u v J h i σ
    let W (σ : I → Spin N) := Real.exp (visibleExchange a b u v J σ)
    have hG : Continuous G := (cutoff a b T).continuous.mul hc
    have hW : Continuous W := hv.rexp
    have hG0 (σ) : 0 ≤ G σ := mul_nonneg (cutoff_nonneg T σ) (numer_nonneg hJ hh i σ)
    have hf : Continuous fun s : Spin N => ramp (radius a b s) := continuous_ramp.comp hr
    have h1 (σ : I → Spin N) : p / Real.exp (2 * L) *
        ∫ s, G (Function.update σ j s) * W (Function.update σ j s) ∂sphereLaw N ≤
          ∫ s, ramp (radius a b s) * (G (Function.update σ j s) * W (Function.update σ j s))
            ∂sphereLaw N := by
      have hu : Continuous fun s : Spin N => Function.update σ j s :=
        continuous_const.update j continuous_id
      have h2 := integral_weight_ge (sphereLaw N) hf (hG.comp hu) (hW.comp hu)
        (fun _ => ramp_nonneg _) (fun _ => hG0 _) (fun _ => (Real.exp_pos _).le)
        (Real.exp_pos (2 * L)) (fun s t => ?_) fun s t => ?_
      · refine le_trans ?_ h2
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (Real.exp_pos _).le) ?_
        exact integral_nonneg fun s => mul_nonneg (hG0 _) (Real.exp_pos _).le
      · change Real.exp _ ≤ Real.exp (2 * L) * Real.exp _
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ((visible_update hJ σ j s t).trans ?_)
        linarith only [hT j (Finset.mem_insert_self j T)]
      · have hm {s t : Spin N} (hst : radius a b s ≤ radius a b t) :
            G (Function.update σ j s) ≤ G (Function.update σ j t) := by
          have h3 (l : I) : radius a b (Function.update σ j s l) ≤
              radius a b (Function.update σ j t l) := by
            by_cases hl : l = j
            · subst hl
              simpa using hst
            · rw [Function.update_of_ne hl, Function.update_of_ne hl]
          exact mul_le_mul (cutoff_mono T h3) (numer_mono hJ hh i h3) (numer_nonneg hJ hh i _)
            (cutoff_nonneg T _)
        rcases le_total (radius a b s) (radius a b t) with hst | hst
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ramp_mono hst))
            (sub_nonpos.mpr (hm hst))
        · exact mul_nonneg (sub_nonneg.mpr (ramp_mono hst)) (sub_nonneg.mpr (hm hst))
    have hGW : Continuous fun σ => G σ * W σ := hG.mul hW
    have hfG : Continuous fun σ : I → Spin N => ramp (radius a b (σ j)) * (G σ * W σ) :=
      (hf.comp (continuous_apply j)).mul hGW
    have hu : Continuous fun q : (I → Spin N) × Spin N => Function.update q.1 j q.2 :=
      continuous_fst.update j continuous_snd
    have hin (F : (I → Spin N) → ℝ) (hF : Continuous F) :
        Continuous fun σ => ∫ s, F (Function.update σ j s) ∂sphereLaw N := by
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := sphereLaw N)
          (f := fun σ s => F (Function.update σ j s)) (hF.comp hu) isCompact_univ
    have h4 : p / Real.exp (2 * L) * ∫ σ, G σ * W σ ∂prior I N ≤
        ∫ σ, ramp (radius a b (σ j)) * (G σ * W σ) ∂prior I N := by
      have e1 := Threshold.spin_insert j hGW
      have e2 := Threshold.spin_insert j hfG
      simp only [Function.update_self] at e2
      change _ * (∫ σ, G σ * W σ ∂spinProduct N I) ≤ ∫ σ, _ ∂spinProduct N I
      rw [e1, e2, ← integral_const_mul]
      refine integral_mono ((hi _ (hin _ hGW)).const_mul _) (hi _ ?_) h1
      have h5 := hin _ hfG
      simpa only [Function.update_self] using h5
    have hD : 0 ≤ p / Real.exp (2 * L) := by positivity
    rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih hD).trans ?_
    refine le_trans (le_of_eq ?_) (h4.trans_eq ?_)
    · refine congrArg _ (integral_congr_ae (ae_of_all _ fun σ => ?_))
      exact (mul_assoc _ _ _).symm
    · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [G, W, cutoff_apply, Finset.prod_insert hj]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
