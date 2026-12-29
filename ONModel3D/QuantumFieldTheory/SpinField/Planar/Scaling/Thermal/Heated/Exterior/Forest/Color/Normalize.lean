module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The two magnetic slots per pair absorb one box density in the
coefficient of the normalized legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color

open Critical Collision NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Threshold (boxDensity boxDensity_pos)
open Equator.Rigid (factor)

variable {ν : State} {R k : ℕ}

theorem normalized (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (hR : 0 < R) (X : Config 2 (k+k))
    (hx : ∀ i, Collision.cell (reciprocal R hR) (X i) ∈ box R) :
    ∃ d : (Fin (k+k) → Fin 2) → ℝ,
      (∀ c, |d c| ≤ (factor ν S p R hR * boxDensity ν R)^k) ∧
      ∀ σ, insertion ν S p R hR X σ = ∑ c, d c * ∏ i, Dose.Prediction.leg ν R true (c i)
        (Collision.cell (reciprocal R hR) (X i),0) σ := by
  obtain ⟨d,hd,he⟩ := expand k
  have hp := boxDensity_pos hν hR
  have hf : 0 ≤ factor ν S p R hR := sq_nonneg _
  refine ⟨fun c => (factor ν S p R hR * boxDensity ν R)^k * d c,fun c => ?_,fun σ => ?_⟩
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (factor ν S p R hR * boxDensity ν R)^k)]
    exact mul_le_of_le_one_right (by positivity) (hd c)
  rw [insertion,he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hh (i : Fin (k+k)) : (Collision.cell (reciprocal R hR) (X i),0) ∈ Dose.Forest.sites R :=
    Finset.mem_product.mpr ⟨hx i,Finset.mem_singleton_self _⟩
  simp only [Dose.Prediction.leg,hh,ite_true,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Function.comp_apply]
  rw [pow_add,← mul_pow,Real.mul_self_sqrt hp.le,mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color
end
