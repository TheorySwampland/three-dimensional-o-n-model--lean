module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Pair
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Angle

/-! The weight of one plane integrated over its angles. Both the partition function
with a visible factor and the integral with an imaginary rotation are integrals
of positive functions of the other components -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {u v : E → I}
  {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

/-- The integral over the angles of one plane with an imaginary rotation. -/
def planePart (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (t : E → ℝ)
    (σ : I → Spin N) : ℝ≥0∞ :=
  ENNReal.ofReal (tablePartition (charge u v) (coupling a b u v J h σ) (Sum.elim t 0)).re

/-- The integral of the full weight with an imaginary rotation of one plane. -/
def spun (a b : Fin N) (u v : E → I) (J : E → ℝ) (H : (I → Spin N) → ℝ) (t : E → ℝ) : ℝ :=
  (∫ σ, Complex.exp (twist u v J a b t σ) * (Real.exp (H σ) : ℂ) ∂prior I N).re

theorem planePart_place (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) (x : I → Circle) :
    planePart a b u v J h t (place hab σ x) = planePart a b u v J h t σ := by
  rw [planePart, coupling_place, planePart]

theorem planePart_eq (t : E → ℝ) (σ : I → Spin N) : planePart a b u v J h t σ =
    ENNReal.ofReal (localRatio a b u v J h t σ) *
      ENNReal.ofReal (XY.partition (charge u v) (coupling a b u v J h σ) 1) := by
  rw [localRatio, ← ENNReal.ofReal_mul' (XY.partition_pos _ _ _).le,
    div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne', planePart]

theorem planePart_zero (σ : I → Spin N) : planePart a b u v J h 0 σ =
    ENNReal.ofReal (XY.partition (charge u v) (coupling a b u v J h σ) 1) := by
  have h0 : (Sum.elim 0 0 : E ⊕ I → ℝ) = 0 := by
    funext k
    cases k <;> rfl
  rw [planePart, h0, tablePartition_zero, Complex.ofReal_re]

theorem continuous_partition : Continuous fun σ : I → Spin N =>
    XY.partition (charge u v) (coupling a b u v J h σ) 1 := FixedCenter.Large.Plane.continuous_integral FixedCenter.Large.Plane.continuous_weight

theorem measurable_planePart (t : E → ℝ) : Measurable (planePart (N := N) a b u v J h t) := by
  have he : planePart (N := N) a b u v J h t = fun σ =>
      ENNReal.ofReal (localRatio a b u v J h t σ) *
        ENNReal.ofReal (XY.partition (charge u v) (coupling a b u v J h σ) 1) :=
    funext fun σ => planePart_eq t σ
  rw [he]
  exact (continuous_localRatio t).measurable.ennreal_ofReal.mul
    continuous_partition.measurable.ennreal_ofReal

omit [Fintype I] in
theorem continuous_visibleExchange :
    Continuous (visibleExchange (I := I) (N := N) a b u v J) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_subtypeVal.comp ((continuous_spinProj a b).comp (continuous_apply (u e)))).inner
      (𝕜 := ℝ) (continuous_subtypeVal.comp ((continuous_spinProj a b).comp (continuous_apply (v e)))))

/-- A visible factor in the partition function. -/
theorem lintegral_energy (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U)
    {G : (I → Spin N) → ℝ≥0∞} (hG : Measurable G) (hv : ∀ σ x, G (place hab σ x) = G σ) :
    ∫⁻ σ, G σ * ENNReal.ofReal (Real.exp (energy a u v J h U σ)) ∂prior I N =
      ∫⁻ σ, G σ * (ENNReal.ofReal (Real.exp (visibleExchange a b u v J σ + U σ)) *
        planePart a b u v J h 0 σ) ∂prior I N := by
  have m1 : Measurable fun σ => G σ * ENNReal.ofReal (Real.exp (energy a u v J h U σ)) :=
    hG.mul (FixedCenter.Large.Plane.continuous_energy hc).rexp.measurable.ennreal_ofReal
  have m2 : Measurable fun σ => G σ * (ENNReal.ofReal (Real.exp (visibleExchange a b u v J σ + U σ)) *
      planePart a b u v J h 0 σ) := hG.mul
    ((continuous_visibleExchange.add hc).rexp.measurable.ennreal_ofReal.mul (measurable_planePart 0))
  rw [lintegral_joined hab m1, lintegral_joined hab m2]
  refine lintegral_congr fun ω => ?_
  let σ := joined I hab (ω,1)
  change ∫⁻ x, G (place hab σ x) * ENNReal.ofReal (Real.exp (energy a u v J h U (place hab σ x)))
    ∂XY.product I = ∫⁻ x, G (place hab σ x) * (ENNReal.ofReal
      (Real.exp (visibleExchange a b u v J (place hab σ x) + U (place hab σ x))) *
        planePart a b u v J h 0 (place hab σ x)) ∂XY.product I
  have hx (x : I → Circle) : visibleExchange a b u v J (place hab σ x) =
      visibleExchange a b u v J σ := by simp only [visibleExchange, spinProj_place]
  simp only [hv, hx, hU σ _, planePart_place, exp_energy_place hab hU,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hw := XY.continuous_angleWeight (charge u v) (coupling a b u v J h σ) 1
  rw [lintegral_const_mul _ (hw.measurable.ennreal_ofReal.const_mul _),
    lintegral_const_mul _ hw.measurable.ennreal_ofReal, lintegral_const, measure_univ, mul_one,
    planePart_zero, XY.partition, ofReal_integral_eq_lintegral_ofReal
      (hw.integrable_of_hasCompactSupport (.of_compactSpace _))
        (.of_forall fun x => (Real.exp_pos _).le)]

/-- The twisted integral as an integral of a positive visible function. -/
theorem spun_eq (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (hU : Visible hab U)
    (hc : Continuous U) (t : E → ℝ) :
    ENNReal.ofReal (spun a b u v J (energy a u v J h U) t) =
      ∫⁻ σ, ENNReal.ofReal (Real.exp (visibleExchange a b u v J σ + U σ)) *
        planePart a b u v J h t σ ∂prior I N := by
  have h1 := integral_twist (u := u) (v := v) hab hJ hh hU hc t (F := fun _ => 1)
    continuous_const fun _ _ => rfl
  simp only [mul_one] at h1
  have hr (σ : I → Spin N) : 0 ≤ localRatio a b u v J h t σ :=
    zero_le_one.trans (one_le_localRatio hJ hh t σ)
  have hl : Continuous fun σ => localRatio a b u v J h t σ * Real.exp (energy a u v J h U σ) :=
    (continuous_localRatio t).mul (FixedCenter.Large.Plane.continuous_energy hc).rexp
  have h2 : spun a b u v J (energy a u v J h U) t =
      ∫ σ, localRatio a b u v J h t σ * Real.exp (energy a u v J h U σ) ∂prior I N := by
    rw [spun, h1]
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [h2, ofReal_integral_eq_lintegral_ofReal
    (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun σ => mul_nonneg (hr σ) (Real.exp_pos _).le)]
  have h3 := lintegral_energy (u := u) (v := v) (J := J) (h := h) hab hU hc
    (G := fun σ => ENNReal.ofReal (localRatio a b u v J h t σ))
      (continuous_localRatio t).measurable.ennreal_ofReal fun σ x =>
        congrArg ENNReal.ofReal (localRatio_congr t fun i => radius_place hab σ x i)
  simp only [ENNReal.ofReal_mul (hr _)]
  rw [h3]
  refine lintegral_congr fun σ => ?_
  rw [planePart_eq t, planePart_zero]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
