module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Direct

/-! The scalar entropy payment for a second family, tested in the auxiliary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram
open Five.Change (Moment)
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  {μ ν : Measure Ω} {D B : ℝ} {R : Ω → S} {θ : Ω → V → Circle}
  {χ : E → XY.Charge V} {A : S → E → ℝ}

variable (ξ : J → XY.Charge V) {K : Type} [Fintype K] (η : K → XY.Charge V)

theorem auxiliary_mean_bound (χ : E → XY.Charge V)
    {U : E → ℝ} {b : J → ℝ} (hU : ∀ e, 0 ≤ U e) (hb : ∀ j, 0 ≤ b j) (t : ℝ) :
    Real.exp (t * (∑ k, auxiliary χ ξ U b (η k)) - payment χ ξ U b) ≤
      ∫ y, Real.exp (t * ∑ k, XY.re (η k y)) ∂law χ U := by
  let f (y : V → Circle) := t * ∑ k, XY.re (η k y)
  have hf : Continuous f := continuous_const.mul (continuous_finsetSum _ fun k _ =>
    XY.continuous_re.comp (map_continuous (η k)))
  have hp : 0 < ∫ y, Real.exp (f y) ∂law χ U :=
    integral_exp_pos (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he : (∫ y, f y ∂auxiliaryLaw χ ξ U b) = t * ∑ k, auxiliary χ ξ U b (η k) := by
    have hi (k : K) : Integrable (fun y => XY.re (η k y)) (auxiliaryLaw χ ξ U b) :=
      (XY.continuous_re.comp (map_continuous (η k))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [show f = (fun y => t * ∑ k, XY.re (η k y)) from rfl, integral_const_mul,
      integral_finsetSum _ fun k _ => hi k]
    simp only [auxiliaryLaw, integral_charge, auxiliary]
  rw [← he]
  exact (Real.le_log_iff_exp_le hp).mp (auxiliary_test χ ξ hU hb hf)

variable (g : Projects μ R θ χ A)
include g

theorem Projects.calibrate {b : S → J → ℝ} (hb : Measurable b) (hp : ∀ r j, 0 ≤ b r j)
    (t : ℝ) (hm : Moment μ (fun ω => t * ∑ k, XY.re (η k (θ ω))) B) :
    Moment μ (fun ω => t * (∑ k, auxiliary χ ξ (A (R ω)) (b (R ω)) (η k)) -
      payment χ ξ (A (R ω)) (b (R ω))) B := by
  let f (r : S) := t * (∑ k, auxiliary χ ξ (A r) (b r) (η k)) - payment χ ξ (A r) (b r)
  have hf : Measurable f :=
    (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
      measurable_auxiliary χ ξ g.rate hb (η k))).sub (measurable_payment χ ξ g.rate hb)
  let u (y : V → Circle) := t * ∑ k, XY.re (η k y)
  have hu : Continuous u := continuous_const.mul (continuous_finsetSum _ fun k _ =>
    XY.continuous_re.comp (map_continuous (η k)))
  refine g.compare (F := fun r _ => f r) (G := fun _ => u) (hf.comp measurable_fst)
    (hu.measurable.comp measurable_snd) (fun _ => continuous_const) (fun _ => hu) ?_ hm
  intro ω hA
  rw [integral_const, probReal_univ, one_smul]
  exact auxiliary_mean_bound ξ η χ hA (hp _) t

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
