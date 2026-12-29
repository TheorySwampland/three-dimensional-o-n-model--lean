module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! A scalar vacuum coefficient may be expanded before integrating
over energy and the compact spacetime window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory Complex Vacuum

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → ℂ} {r a b : X → ℝ}

def tangent (A : X → ℂ) (r a : X → ℝ) (p : X) := A p * wave (r p) * (a p : ℂ)

theorem wave_integrable (hA : Integrable A μ) (hr : Measurable r) :
    Integrable (fun p => A p * wave (r p)) μ := by
  have hm : Measurable (fun p => wave (r p)) := by unfold wave; fun_prop
  exact hA.mul_bdd (c := 1) hm.aestronglyMeasurable (.of_forall fun p => (unit _).le)

theorem tangent_integrable (hA : Integrable A μ) (hr : Measurable r) (ha : Measurable a)
    (hi : Integrable (fun p => ‖A p‖ * |a p|) μ) :
    Integrable (tangent A r a) μ := by
  refine hi.mono' ((wave_integrable hA hr).1.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable ha.aestronglyMeasurable)) ?_
  exact .of_forall fun p => by
    rw [tangent,norm_mul,norm_mul,unit,mul_one,norm_real,Real.norm_eq_abs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x : E}

theorem expansion (hA : Integrable A μ) (hr : Measurable r) (ha : Measurable a)
    (hb : Measurable b) (hi : Integrable (fun p => ‖A p‖ * |a p|) μ)
    (hj : Integrable (fun p => ‖A p‖ * (2 * a p^2 + |a p| + |b p|)) μ)
    (h : ∀ s, diagonal Ω M x s =
      ∫ p, A p * wave (r p + Real.sinh s * a p + (Real.cosh s - 1) * b p) ∂μ) :
    Expansion Ω M x (I * ∫ p, tangent A r a p ∂μ) := by
  let B := fun p => ‖A p‖ * (2 * a p^2 + |a p| + |b p|)
  have h₀ : diagonal Ω M x 0 = ∫ p, A p * wave (r p) ∂μ := by simp [h]
  refine ⟨∫ p, B p ∂μ,integral_nonneg (fun p => by unfold B; positivity),?_⟩
  intro s hs
  let f := fun p => r p + Real.sinh s * a p + (Real.cosh s - 1) * b p
  have hf : Measurable f := by unfold f; fun_prop
  have hd := tangent_integrable hA hr ha hi
  rw [h₀,h s,← integral_sub (wave_integrable hA hf) (wave_integrable hA hr),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((wave_integrable hA hf).sub' (wave_integrable hA hr))
      ((hd.const_mul I).const_mul s), ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hj.mul_const _)
  refine .of_forall fun p => ?_
  change ‖A p * wave (f p) - A p * wave (r p) -
    (s:ℂ) * (I * tangent A r a p)‖ ≤ B p * s^2
  rw [show A p * wave (f p) - A p * wave (r p) - (s:ℂ) * (I * tangent A r a p) =
    A p * (wave (f p) - wave (r p) - (s:ℂ) * (wave (r p) * (I * a p))) by
      unfold tangent; ring,norm_mul]
  exact (mul_le_mul_of_nonneg_left (remainder hs _ _ _) (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
end
