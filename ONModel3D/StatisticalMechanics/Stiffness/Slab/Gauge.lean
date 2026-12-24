module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Leg
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Block
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-! A site-dependent rotation moves the angles of the field legs to the edges.
The identity holds for complex angles by analytic continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang Filter
open LayerBridge.Capacity (exchange)
open FixedCenter.Large (contact wedge)
open FixedCenter.Large.Charge (Turn plane plane_op)
open scoped InnerProductSpace Topology

variable {I E K : Type} [Fintype E] [Fintype K] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {κ : K → I} {g d : K → ℝ} {φ : I → ℝ}


/-- The exponent after the rotation by `w φ`. The legs start at the angles `θ d`. -/
def gaugeAction (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ) (φ : I → ℝ)
    (θ w : ℂ) (σ : I → Spin N) : ℂ :=
  (exchange u v J σ : ℂ) + ∑ e, (J e : ℂ) *
      ((Complex.cos (w * (φ (v e) - φ (u e) : ℝ)) - 1) * (contact i j (σ (u e)) (σ (v e)) : ℂ) +
        Complex.sin (w * (φ (v e) - φ (u e) : ℝ)) * (wedge i j (σ (u e)) (σ (v e)) : ℂ)) +
    ∑ k, (g k : ℂ) * (Complex.cos (θ * d k + w * (d k - φ (κ k) : ℝ)) * ((σ (κ k)).val i : ℂ) -
      Complex.sin (θ * d k + w * (d k - φ (κ k) : ℝ)) * ((σ (κ k)).val j : ℂ))

/-- A coordinate as a complex continuous function. -/
def coordMap (x : I) (c : Fin N) : C(I → Spin N, ℂ) :=
  ⟨fun σ => ((σ x).val c : ℂ), Complex.continuous_ofReal.comp ((EuclideanSpace.proj c).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply x)))⟩

/-- The exponent as a continuous function of the spins. -/
def gaugeMap (i j : Fin N) (u v : E → I) (J : E → ℝ) (κ : K → I) (g d : K → ℝ) (φ : I → ℝ)
    (θ w : ℂ) : C(I → Spin N, ℂ) :=
  ∑ e, (J e : ℂ) • (∑ c, coordMap (u e) c * coordMap (v e) c) + ∑ e, (J e : ℂ) •
      ((Complex.cos (w * (φ (v e) - φ (u e) : ℝ)) - 1) •
          (coordMap (u e) i * coordMap (v e) i + coordMap (u e) j * coordMap (v e) j) +
        Complex.sin (w * (φ (v e) - φ (u e) : ℝ)) •
          (coordMap (u e) i * coordMap (v e) j - coordMap (u e) j * coordMap (v e) i)) +
    ∑ k, (g k : ℂ) • (Complex.cos (θ * d k + w * (d k - φ (κ k) : ℝ)) • coordMap (κ k) i -
      Complex.sin (θ * d k + w * (d k - φ (κ k) : ℝ)) • coordMap (κ k) j)

theorem gaugeMap_apply (θ w : ℂ) (σ : I → Spin N) :
    gaugeMap i j u v J κ g d φ θ w σ = gaugeAction i j u v J κ g d φ θ w σ := by
  have hi (s t : Spin N) : ⟪s.val, t.val⟫_ℝ = ∑ c, s.val c * t.val c :=
    FixedCenter.Large.Charge.Pairing.inner_eq_sum _ _
  simp only [gaugeMap, gaugeAction, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul, coordMap,
    ContinuousMap.coe_mk, exchange, hi, contact, wedge]
  push_cast
  rfl

theorem differentiable_gaugeMap (θ : ℂ) :
    Differentiable ℂ (gaugeMap (N := N) i j u v J κ g d φ θ) := by
  unfold gaugeMap
  have h1 (a b : ℂ) : Differentiable ℂ fun w : ℂ => Complex.cos (a + w * b) := by fun_prop
  have h2 (a b : ℂ) : Differentiable ℂ fun w : ℂ => Complex.sin (a + w * b) := by fun_prop
  have h3 (b : ℂ) : Differentiable ℂ fun w : ℂ => Complex.cos (w * b) - 1 := by fun_prop
  have h4 (b : ℂ) : Differentiable ℂ fun w : ℂ => Complex.sin (w * b) := by fun_prop
  refine ((differentiable_const _).add ?_).add ?_
  · exact Differentiable.fun_sum fun e _ =>
      (((h3 _).smul_const _).fun_add ((h4 _).smul_const _)).fun_const_smul _
  · exact Differentiable.fun_sum fun k _ =>
      (((h1 _ _).smul_const _).fun_sub ((h2 _ _).smul_const _)).fun_const_smul _

variable [Fintype I]

theorem differentiable_gauge (θ : ℂ) : Differentiable ℂ fun w =>
    ∫ σ, Complex.exp (gaugeAction (N := N) i j u v J κ g d φ θ w σ) ∂prior I N := by
  simpa only [gaugeMap_apply] using
    differentiable_exponential (μ := prior I N) (differentiable_gaugeMap (N := N) (i := i) (j := j)
      (u := u) (v := v) (J := J) (κ := κ) (g := g) (d := d) (φ := φ) θ)

omit [Fintype I] in
theorem legAction_eq_gauge (z : ℂ) (σ : I → Spin N) :
    legAction i j u v J κ g d z σ = gaugeAction i j u v J κ g d 0 0 z σ := by
  simp [legAction, gaugeAction]

theorem differentiable_legValue : Differentiable ℂ (legValue (N := N) i j u v J κ g d) := by
  have h := differentiable_gauge (N := N) (i := i) (j := j) (u := u) (v := v) (J := J) (κ := κ)
    (g := g) (d := d) (φ := 0) 0
  simp only [← legAction_eq_gauge] at h
  exact h

/-- The products of two spins in the plane of the rotation. -/
theorem inner_op (hij : i ≠ j) (s t : Spin N) :
    ⟪(plane hij).turn.op s.val, (plane hij).turn.op t.val⟫_ℝ = contact i j s t ∧
      ⟪s.val, (plane hij).turn.op t.val⟫_ℝ = -wedge i j s t := by
  constructor
  · rw [plane_op, plane_op, FixedCenter.Large.Charge.Pairing.inner_eq_sum,
      Finset.sum_eq_add i j hij]
    · simp [hij.symm, contact, add_comm]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  · rw [plane_op, FixedCenter.Large.Charge.Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp [hij.symm, wedge]
      ring
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem rotate_first (hij : i ≠ j) (t : ℝ) (s : SpinSpace N) :
    (plane hij).turn.rotate t s i = Real.cos t * s i - Real.sin t * s j := by
  simp only [Turn.rotate, plane_op, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ite_true, hij.symm,
    ite_false]
  ring

theorem rotate_second (hij : i ≠ j) (t : ℝ) (s : SpinSpace N) :
    (plane hij).turn.rotate t s j = Real.sin t * s i + Real.cos t * s j := by
  simp only [Turn.rotate, plane_op, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ite_true, hij.symm,
    ite_false]
  ring

/-- The rotation is a change of variables at real angles. -/
theorem gauge_real (hij : i ≠ j) (θ : ℂ) (w : ℝ) :
    legValue (N := N) i j u v J κ g d (θ + w) =
      ∫ σ, Complex.exp (gaugeAction i j u v J κ g d φ θ w σ) ∂prior I N := by
  let T := (plane hij).turn
  let F : (I → Spin N) ≃ₜ (I → Spin N) :=
    Homeomorph.piCongrRight fun x => rotateSpin (T.rotation (-(w * φ x)))
  have hF : MeasurePreserving F (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun x => rotateSpin (T.rotation (-(w * φ x)))) fun _ => rotateSpin_measurePreserving _
  refine (hF.integral_comp F.measurableEmbedding _).symm.trans
    (integral_congr_ae (ae_of_all _ fun σ => congrArg Complex.exp ?_))
  have hv (x : I) : (F σ x).val = T.rotate (-(w * φ x)) (σ x).val := rfl
  have h1 (x y : I) : ⟪(F σ x).val, (F σ y).val⟫_ℝ = ⟪(σ x).val, (σ y).val⟫_ℝ +
      (Real.cos (w * (φ y - φ x)) - 1) * contact i j (σ x) (σ y) +
        Real.sin (w * (φ y - φ x)) * wedge i j (σ x) (σ y) := by
    rw [hv, hv, T.inner_rotate_rotate, T.inner_rotate_right, (inner_op hij _ _).1,
      (inner_op hij _ _).2, show -(w * φ y) - -(w * φ x) = -(w * (φ y - φ x)) by ring,
      Real.cos_neg, Real.sin_neg]
    ring
  have hE : (exchange u v J (F σ) : ℂ) = (exchange u v J σ : ℂ) + ∑ e, (J e : ℂ) *
      ((Complex.cos (w * (φ (v e) - φ (u e) : ℝ)) - 1) * (contact i j (σ (u e)) (σ (v e)) : ℂ) +
        Complex.sin (w * (φ (v e) - φ (u e) : ℝ)) * (wedge i j (σ (u e)) (σ (v e)) : ℂ)) := by
    simp only [exchange, h1]
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [legAction, gaugeAction, hE]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  have h4 : ((F σ (κ k)).val i : ℂ) = Complex.cos (w * φ (κ k)) * ((σ (κ k)).val i : ℂ) +
      Complex.sin (w * φ (κ k)) * ((σ (κ k)).val j : ℂ) := by
    rw [hv, rotate_first hij, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h5 : ((F σ (κ k)).val j : ℂ) = -Complex.sin (w * φ (κ k)) * ((σ (κ k)).val i : ℂ) +
      Complex.cos (w * φ (κ k)) * ((σ (κ k)).val j : ℂ) := by
    rw [hv, rotate_second hij, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h6 : θ * d k + w * (d k - φ (κ k) : ℝ) = (θ + w) * d k - w * φ (κ k) := by
    push_cast
    ring
  rw [h4, h5, h6, Complex.cos_sub, Complex.sin_sub]
  ring

/-- The rotation formula for complex angles. -/
theorem legValue_gauge (hij : i ≠ j) (φ : I → ℝ) (θ w : ℂ) :
    legValue (N := N) i j u v J κ g d (θ + w) =
      ∫ σ, Complex.exp (gaugeAction i j u v J κ g d φ θ w σ) ∂prior I N := by
  have h1 : Differentiable ℂ fun w => legValue (N := N) i j u v J κ g d (θ + w) :=
    differentiable_legValue.comp (differentiable_id.const_add θ)
  have h2 := differentiable_gauge (N := N) (i := i) (j := j) (u := u) (v := v) (J := J) (κ := κ)
    (g := g) (d := d) (φ := φ) θ
  have ht : Tendsto (fun k : ℕ => ((1 / ((k:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (h1.differentiableOn.analyticOnNhd isOpen_univ) (h2.differentiableOn.analyticOnNhd isOpen_univ)
      (ht.frequently (Frequently.of_forall fun k => gauge_real hij θ _))) w

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
