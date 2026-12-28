module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Charge
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Moment
import ONModel3D.StatisticalMechanics.CenterPlane.Neighbors
import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
import ONModel3D.StatisticalMechanics.SingleSite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# A single-site angular derivative for integer charges

The derivative of the weighted sine is a linear combination of cosines.
Integrating it over the updated spin gives zero for each exterior
configuration, before any expectation over the exterior.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Charge

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open StatisticalMechanics.Stiffness.Spectator
open scoped InnerProductSpace

/-- The six neighbors, with the positive direction listed first. -/
def neighbor (x : Site) (d : Fin 3 × Bool) : Site :=
  if d.2 then x + Pi.single d.1 1 else x - Pi.single d.1 1

/-- Charge difference along an outgoing oriented edge. -/
def bond (x : Site) (d : Fin 3 × Bool) : Site →₀ ℤ := delta x - delta (neighbor x d)

theorem neighbor_ne (x : Site) (d : Fin 3 × Bool) : neighbor x d ≠ x := by
  intro e
  have hi := congrFun e d.1
  unfold neighbor at hi
  split at hi <;> simp at hi

theorem bond_apply (x : Site) (d : Fin 3 × Bool) : bond x d x = 1 := by
  simp [bond, delta, neighbor_ne x d]

/-- The exponent of the single-site conditional density before multiplying by β. -/
def incident (x : Site) : Observable := fun σ => ∑ d, cosine (bond x d) σ

/-- The observable whose product with the local weight is an angular derivative. -/
def balance (β : ℝ) (k : Site →₀ ℤ) (x : Site) : Observable :=
  (k x : ℝ) • cosine k -
    (β / 2) • ∑ d, (cosine (k - bond x d) - cosine (k + bond x d))

theorem incident_eq (x : Site) (σ : SpinConfiguration 2) :
    incident x σ = Pressure.energy 2 (incidentBonds {x}) σ := by
  rw [CenterPlane.energy_singleton, CenterPlane.neighborProbe_apply]
  simp [incident, bond, Fintype.sum_prod_type, neighbor, cosine_bond]

theorem continuous_incident (x : Site) : Continuous (incident x) :=
  continuous_finsetSum _ fun _ _ => continuous_cosine _

theorem continuous_balance (β : ℝ) (k : Site →₀ ℤ) (x : Site) :
    Continuous (balance β k x) := by
  refine ((continuous_cosine k).const_smul _).sub (Continuous.const_smul ?_ (β / 2))
  rw [show (∑ d, (cosine (k - bond x d) - cosine (k + bond x d))) =
      (fun σ => ∑ d, (cosine (k - bond x d) - cosine (k + bond x d)) σ) from
    funext fun σ => Finset.sum_apply _ _ _]
  exact continuous_finsetSum _ fun _ _ => (continuous_cosine _).sub (continuous_cosine _)

theorem deriv_sine (k : Site →₀ ℤ) (σ : SpinConfiguration 2) (x : Site) (z : Circle) (t : ℝ) :
    HasDerivAt (fun a => sine k (pin σ x (Circle.exp a * z)))
      ((k x : ℝ) * cosine k (pin σ x (Circle.exp t * z))) t := by
  have h := (hasDerivAt_im (phase k (pin σ x z)) ((k x : ℝ) * t)).comp t
    ((hasDerivAt_id' t).const_mul (k x : ℝ))
  simpa only [Function.comp_def, Circle.exp_intCast_mul, ← phase_pin, mul_one,
    mul_comm _ (k x : ℝ), sine, cosine] using h

theorem deriv_cosine (k : Site →₀ ℤ) (σ : SpinConfiguration 2) (x : Site) (z : Circle) (t : ℝ) :
    HasDerivAt (fun a => cosine k (pin σ x (Circle.exp a * z)))
      (-sine k (pin σ x (Circle.exp t * z)) * (k x : ℝ)) t := by
  have h := (hasDerivAt_re (phase k (pin σ x z)) ((k x : ℝ) * t)).comp t
    ((hasDerivAt_id' t).const_mul (k x : ℝ))
  simpa only [Function.comp_def, Circle.exp_intCast_mul, ← phase_pin, mul_one, sine, cosine] using h

theorem deriv_incident (σ : SpinConfiguration 2) (x : Site) (z : Circle) (t : ℝ) :
    HasDerivAt (fun a => incident x (pin σ x (Circle.exp a * z)))
      (-(∑ d, sine (bond x d) (pin σ x (Circle.exp t * z)))) t := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun d _ => ?_
  simpa only [bond_apply, Int.cast_one, mul_one] using deriv_cosine (bond x d) σ x z t

theorem deriv_weighted_sine (β : ℝ) (k : Site →₀ ℤ) (σ : SpinConfiguration 2)
    (x : Site) (z : Circle) (t : ℝ) :
    HasDerivAt (fun a => sine k (pin σ x (Circle.exp a * z)) *
      Real.exp (β * incident x (pin σ x (Circle.exp a * z))))
        (balance β k x (pin σ x (Circle.exp t * z)) *
          Real.exp (β * incident x (pin σ x (Circle.exp t * z)))) t := by
  refine ((deriv_sine k σ x z t).mul ((deriv_incident σ x z t).const_mul β).exp).congr_deriv ?_
  simp only [balance, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    cosine_difference, ← Finset.mul_sum]
  ring

theorem integral_balance (β : ℝ) (k : Site →₀ ℤ) (σ : SpinConfiguration 2) (x : Site) :
    (∫ z, balance β k x (pin σ x z) * Real.exp (β * incident x (pin σ x z)) ∂XY.uniform) = 0 := by
  have hw : Continuous fun z => Real.exp (β * incident x (pin σ x z)) :=
    (continuous_const.mul ((continuous_incident x).comp (continuous_pin σ x))).rexp
  exact integral_rotation_zero (((continuous_sine k).comp (continuous_pin σ x)).mul hw)
    (((continuous_balance β k x).comp (continuous_pin σ x)).mul hw) (deriv_weighted_sine β k σ x)

theorem finiteExpectation_balance (β : ℝ) (k : Site →₀ ℤ) (σ : SpinConfiguration 2) (x : Site) :
    finiteExpectation β {x} (fun y => (σ y).val)
      (fun η => balance β k x (fillRegion {x} σ η)) = 0 := by
  have h := integral_balance β k σ x
  rw [← XY.point_preserving.integral_comp XY.point.isClosedEmbedding.measurableEmbedding] at h
  simp only [pin, Homeomorph.symm_apply_apply] at h
  unfold finiteExpectation
  dsimp only
  apply div_eq_zero_iff.mpr
  left
  rw [integral_reference_singleton x]
  simpa only [Pressure.weight_energy, fill_singleton, incident_eq] using h

theorem gibbsAverage_balance (k : Site →₀ ℤ) (x : Site) :
    gibbsAverage {x} (balance betaChi k x) = 0 := by
  funext σ
  rw [gibbsAverage_finite (continuous_balance _ _ _).measurable, finiteExpectation_balance]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Charge
end
