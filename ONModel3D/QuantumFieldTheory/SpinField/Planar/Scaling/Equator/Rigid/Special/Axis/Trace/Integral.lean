module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Euclidean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Euclidean plane pair is measured by the same heat coefficient
as the unprojected spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision MeasureTheory NonGaussian
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law)
open Turn (origin)
open Boost (wave)
open Reading (heat)
open Transfer (planePair)
open scoped ComplexConjugate

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {σ : Measure EnergyPoint} {s : ℝ}

theorem norm_atom (n : ℕ) (x a : Plane) (z : EnergyPoint) :
    ‖atom n x a z‖ = ‖bump n x a‖ := by
  rw [atom,norm_mul,Boost.unit,mul_one,Complex.norm_real]

theorem weight_integrable (h : Law (spatial Q) σ) (hs : 0 < s)
    (n m : ℕ) (x y : Plane) :
    Integrable (Function.uncurry (weight s n m x y)) (volume.prod σ) := by
  have hf := (smooth n x).continuous
  have hg := (smooth m y).continuous
  have hu : Integrable (fun r : Plane × Plane => ‖bump n x r.1‖ * ‖bump m y r.2‖) := by
    rw [Measure.volume_eq_prod]
    exact (hf.integrable_of_hasCompactSupport (compact n x)).norm.mul_prod
      (hg.integrable_of_hasCompactSupport (compact m y)).norm
  refine (hu.mul_prod (h.integrable hs)).mono' ?_ (.of_forall fun r => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold Function.uncurry weight atom heat Boost.wave origin
    fun_prop
  · dsimp only [Function.uncurry,weight]
    rw [norm_mul,Complex.norm_real,heat,Real.norm_of_nonneg (Real.exp_pos _).le,norm_mul,
      Complex.norm_conj,norm_atom,norm_atom,mul_comm]

theorem plane_spectrum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (h : Law (spatial Q) σ) (hs : 0 < s)
    (n m : ℕ) (x y : Plane) :
    (planePair Q (bump n x) (bump m y) s : ℂ) =
      ∫ z, (heat s z : ℂ) * (conj (symbol n (0,x) z) * symbol m (0,y) z) ∂σ := by
  have := h.locallyFinite
  rw [planePair,← integral_complex_ofReal]
  refine Eq.trans (integral_congr_ae (.of_forall (weighted hν hS hp hQ h hs n m x y)))
    ((integral_integral_swap (weight_integrable h hs n m x y)).trans ?_)
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [weight]
  rw [integral_const_mul,Measure.volume_eq_prod,
    integral_prod_mul (fun a => conj (atom n x a z)) (fun b => atom m y b z),integral_conj]
  simp only [atom,symbol_space]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
