module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

/-! A fixed law determines its dimension from the infinitesimal two-point
measurement. Conversely the orbit is fixed if all separated observations
have zero response along that orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open FirstZero.Ball (RealWord)
open Speed (spacing)
open Equator.Orbit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem rate_eq_neg (hd : Scales μ Δ) : rate μ p = -Δ := by
  have h := hasDerivAt_log_gain hν hS hp hμ 0
  have he : (fun u => Real.log (gain p (spacing u) μ)) = fun u => -u * Δ := by
    funext u
    rw [gain_eq_rpow hν hS hp hμ hd, Real.log_rpow (spacing u).property]
    rw [mul_comm Δ]
    exact congrArg (· * Δ) (Real.log_exp (-u))
  rw [he, timeAct_zero hν hS hp hμ] at h
  apply h.unique
  simpa only [Pi.neg_apply, neg_one_mul] using! ((hasDerivAt_id' (0 : ℝ)).neg.mul_const Δ)

/-- The dilation identity holds for overlapping signed tests of every order. -/
theorem variation_eq (hd : Scales μ Δ) {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    variation μ l f = -(n : ℝ) * Δ * RealWord μ l f := by
  have h := hasDerivAt_orbit_word hν hS hp hμ l f 0
  simp only [timeAct, act_eq_of_scales hν hS hp hμ hd] at h
  rw [sub_eq_zero.mp (h.unique (hasDerivAt_const _ _)), rate_eq_neg hν hS hp hμ hd,
    mul_neg, ← neg_mul]

theorem response_zero (hd : Scales μ Δ) (i : Separate.Test) : response i p μ = 0 := by
  rw [response, Separate.read, variation_eq hν hS hp hμ hd, rate_eq_neg hν hS hp hμ hd,
    mul_neg, neg_mul, sub_self]

theorem scales_iff_zero_orbit :
    (∃ Δ : ℝ, Scales μ Δ) ↔ ∀ t i, response i p (timeAct p t μ) = 0 := by
  constructor
  · rintro ⟨Δ, hd⟩ t i
    rw [timeAct, act_eq_of_scales hν hS hp hμ hd]
    exact response_zero hν hS hp hμ hd i
  intro hz
  apply scales_of_timeAct_eq hν hS hp hμ
  intro t
  apply Separate.eq hν hS hp (timeAct_mem hν hS hp hμ t) hμ
  intro i
  have hd (u) := hasDerivAt_orbit hν hS hp hμ i u
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv.trans (hz u i)) t 0
  rwa [timeAct_zero hν hS hp hμ] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
