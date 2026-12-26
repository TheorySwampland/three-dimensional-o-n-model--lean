module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure.Four
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weight one finite bridge by the occupation of the far site. The
one- and two-mark identities give its mass and the lower bound for
each near reading, without normalizing by a possibly vanishing mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure

open Filter MeasureTheory NonGaussian Bridge Bridge.Sector Bridge.Arm Bridge.Occupation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open scoped Topology

variable {ν : State} {Λ S : Finset Site} {r : ℕ} {L : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

def tilted (a b d : ↥Λ) : Measure (History ↥Λ) :=
  (Occupation.law G a b).withDensity (fun s => ENNReal.ofReal (time d s))

instance finite_tilted (a b d : ↥Λ) : IsFiniteMeasure (tilted a b d) := by
  have hi : Integrable (time d) (Occupation.law G a b) := by
    refine (integrable_const (1 : ℝ)).mono' (time_measurable d).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (time_bound d s).1]
    exact (time_bound d s).2
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

theorem integral_tilted (a b d : ↥Λ) (f : History ↥Λ → ℝ) :
    (∫ s, f s ∂tilted a b d) = ∫ s, time d s * f s ∂Occupation.law G a b := by
  rw [tilted, integral_withDensity_eq_integral_toReal_smul
    (time_measurable d).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (time_bound d s).1])

theorem mass_le (hν : IsFreeBoundaryState betaChi ν) (a b d : ↥Λ) :
    (tilted a b d).real Set.univ ≤ H ν d.val a.val b.val := by
  have ht := integral_tilted a b d (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, Occupation.first] at ht
  rw [ht]
  refine (half_le_self (pairResponse_nonneg G zero_le_one a b d)).trans ?_
  simp only [pairResponse_eq, Graph.weaken_one, Pi.one_apply, Real.sqrt_one, one_mul]
  rw [← Current.fourier_inv, inv_div]
  refine (Occupation.full hν _).trans_eq ?_
  rw [map_div, map_pow, map_mul, relabel_evaluation, relabel_evaluation, relabel_evaluation, sq]
  rfl

/-- The finite-volume subtraction uses the two actual endpoints. A
translation of a free finite box would change its boundary. -/
def finiteExcess (Λ : Finset Site) (x u v y : Site) : ℝ :=
  Dipole.mixed (freeLaw betaChi Λ) x y v u / 4 -
    freeResponse betaChi_pos.le Λ u v * (fourPoint (freeLaw betaChi Λ) x x y y / 2)

theorem lower (a b d j : ↥Λ) :
    finiteExcess Λ d.val a.val b.val j.val ≤ ∫ s, time j s ∂tilted a b d := by
  rw [integral_tilted, finiteExcess, freeResponse, dite_eq_left ⟨a.property, b.property⟩]
  have h := Occupation.second G a b d j
  rw [residual_one, residual_one, Current.monomial_mul, Current.monomial_mul, charge_unit,
    charge_unit, charge_double, charge_double] at h
  have he : evaluation b * evaluation d ^ 2 / (evaluation a * evaluation j ^ 2) =
      evaluation d ^ 2 / evaluation j ^ 2 * (evaluation b / evaluation a) := by
    rw [div_mul_div_comm, mul_comm (evaluation d ^ 2), mul_comm (evaluation j ^ 2)]
  rw [he, freeGraph_fourier, ← readCharge_moment, map_mul, map_div, map_pow, map_pow,
    relabel_evaluation, relabel_evaluation, map_div, relabel_evaluation, relabel_evaluation,
    sq (evaluation d), sq (evaluation j), freeGraph_fourPoint] at h
  exact h

theorem tendsto_finiteExcess (hν : IsFreeBoundaryState betaChi ν) (x u v y : Site) :
    Tendsto (fun Λ => finiteExcess Λ x u v y) atTop (𝓝 (excess ν x u v y)) := by
  rw [free_unique hν free_at_chi]
  have hm := tendsto_readCharge betaChi_pos.le
    (evaluation x ^ 2 / evaluation y ^ 2 * (evaluation v / evaluation u))
  have hΛ : ∀ U : Finset Site, ∀ᶠ V : Finset Site in atTop, U ⊆ id V :=
    fun U => eventually_ge_atTop U
  exact (hm.div_const 4).sub ((tendsto_freeResponse betaChi_pos.le hΛ u v).mul
    ((tendsto_fourPoint betaChi_pos.le hΛ x x y y).div_const 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure
end
