module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration over the angles of the hidden plane gives the conditional
expectation of the full law, uniform-phase-diagram/arm/rotation.md, lines
32–40. The visible potential is an arbitrary continuous function of the
coordinates outside the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {U F G : (I → Spin N) → ℝ}

/-- The action with a field along `a` and a visible potential. -/
def energy (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (U : (I → Spin N) → ℝ)
    (σ : I → Spin N) : ℝ := exchange u v J σ + projection h a σ + U σ

/-- The part of the exchange energy outside the plane. -/
def visibleExchange (a b : Fin N) (u v : E → I) (J : E → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * ⟪(spinProj a b (σ (u e))).val, (spinProj a b (σ (v e))).val⟫_ℝ

omit [Fintype I] in
theorem continuous_exchange (u v : E → I) (J : E → ℝ) :
    Continuous (exchange (N := N) u v J) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_subtypeVal.comp (continuous_apply (u e))).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply (v e))))

theorem continuous_energy (hU : Continuous U) : Continuous (energy a u v J h U) :=
  ((continuous_exchange u v J).add (continuous_projection h a)).add hU

theorem energy_place (hab : a ≠ b) (hU : Visible hab U) (σ : I → Spin N) (x : I → Circle) :
    energy a u v J h U (place hab σ x) =
      (visibleExchange a b u v J σ + U σ) +
        ∑ k, coupling a b u v J h σ k * XY.re (charge u v k x * 1) := by
  have he (e : E) : ⟪(place hab σ x (u e)).val, (place hab σ x (v e)).val⟫_ℝ =
      ⟪(spinProj a b (σ (u e))).val, (spinProj a b (σ (v e))).val⟫_ℝ +
        radius a b (σ (u e)) * radius a b (σ (v e)) * XY.re (x (u e) / x (v e)) := by
    rw [place, place, inner_joinSpin, XY.re, Circle.coe_div, div_eq_mul_inv,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rfl
  rw [energy, hU, exchange, projection, Fintype.sum_sum_type]
  simp only [he, place_first, charge_edge, charge_site, mul_one, coupling, Sum.elim_inl,
    Sum.elim_inr, mul_add, Finset.sum_add_distrib, visibleExchange, mul_assoc]
  ring

theorem exp_energy_place (hab : a ≠ b) (hU : Visible hab U) (σ : I → Spin N) (x : I → Circle) :
    Real.exp (energy a u v J h U (place hab σ x)) =
      Real.exp (visibleExchange a b u v J σ + U σ) *
        XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x := by
  rw [energy_place hab hU, Real.exp_add]
  rfl

theorem continuous_weight :
    Continuous (fun p : (I → Spin N) × (I → Circle) =>
      XY.angleWeight (charge u v) (coupling a b u v J h p.1) 1 p.2) :=
  (continuous_finsetSum _ fun k _ => ((continuous_coupling a b u v J h k).comp continuous_fst).mul
    ((XY.realTest (charge u v k) 1).continuous.comp continuous_snd)).rexp

omit [Fintype E] in
theorem continuous_integral {G : (I → Spin N) → (I → Circle) → ℝ}
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun σ => ∫ x, G σ x ∂XY.product I) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.product I) hG isCompact_univ

theorem continuous_bracket {F : (I → Spin N) → (I → Circle) → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun σ => bracket a b u v J h σ (F σ)) :=
  (continuous_integral (G := fun σ x => F σ x *
      XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x) (hF.mul continuous_weight)).div
    (continuous_integral (G := fun σ x =>
      XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x) continuous_weight)
    fun _ => (XY.partition_pos _ _ _).ne'

theorem bracket_mul (σ : I → Spin N) (F : (I → Circle) → ℝ) :
    bracket a b u v J h σ F * XY.partition (charge u v) (coupling a b u v J h σ) 1 =
      ∫ x, F x * XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x ∂XY.product I :=
  div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne'

/-- The angles integrate to the partition function of the circle system. -/
theorem integral_place (hab : a ≠ b) (hc : Continuous U) (hF : Continuous F) :
    (∫ σ, F σ * Real.exp (energy a u v J h U σ) ∂prior I N) =
      ∫ ω, ∫ x, F (joined I hab (ω,x)) * Real.exp (energy a u v J h U (joined I hab (ω,x)))
        ∂XY.product I ∂discProduct a b I :=
  integral_joined I hab (hF.mul (continuous_energy hc).rexp)

omit [Fintype I] in
theorem place_joined (hab : a ≠ b) (ω : I → Disc a b) (x y : I → Circle) :
    place hab (joined I hab (ω,x)) y = joined I hab (ω,y) := by
  funext i
  simp only [place, joined, spinProj_joinSpin]

/-- The expectation of the conditional expectation. -/
theorem mean_bracket (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U) (hF : Continuous F) :
    mean (energy a u v J h U) (fun σ => bracket a b u v J h σ (fun x => F (place hab σ x))) =
      mean (energy a u v J h U) F := by
  have hb : Continuous (fun σ => bracket a b u v J h σ (fun x => F (place hab σ x))) :=
    continuous_bracket (F := fun σ x => F (place hab σ x)) (hF.comp (continuous_place hab))
  refine congrArg (· / partition (energy a u v J h U)) ?_
  rw [integral_place hab hc hb, integral_place hab hc hF]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  let σ := joined I hab (ω,1)
  have hj (x : I → Circle) : joined I hab (ω,x) = place hab σ x := (place_joined hab ω 1 x).symm
  simp only [hj, bracket_place, place_place, exp_energy_place hab hU]
  have he (w : (I → Circle) → ℝ) (c : ℝ) (x : I → Circle) :
      w x * (c * XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x) =
        c * (w x * XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x) := by ring
  simp only [he (fun x => F (place hab σ x)), integral_const_mul, ← bracket_mul]
  rw [XY.partition]
  ring

/-- A visible factor passes through the conditional expectation. -/
theorem mean_visible_mul (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U)
    (hG : Visible hab G) (hg : Continuous G) (hF : Continuous F) :
    mean (energy a u v J h U)
        (fun σ => G σ * bracket a b u v J h σ (fun x => F (place hab σ x))) =
      mean (energy a u v J h U) (fun σ => G σ * F σ) := by
  rw [← mean_bracket hab hU hc (show Continuous (fun σ => G σ * F σ) from hg.mul hF)]
  refine congrArg (mean _) (funext fun σ => ?_)
  simp only [hG σ, bracket, XY.angleAverage, mul_assoc, integral_const_mul, mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
