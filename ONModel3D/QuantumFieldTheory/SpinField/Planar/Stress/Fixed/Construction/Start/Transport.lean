module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Start.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Start.Angular

/-!
# Transport of an antipodal pair by a similarity

We transport the inside and outside magnetic pairs in a common frame.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

namespace Start
open Geometry Inversion Matrix ScalarStressKernel
open StressTensor.Primary (move)


def pole (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ)
    (v : Point 2) (A : Tensor) (h : ℝ) : ℝ :=
  splitStress G Δ B h A 0 ![.inl 0, .inl 0] ![v, -v]

def axisPair (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Pairing :=
  pair G Δ ![.inl 0, .inl 0] ![rayPoint .diagonal, -rayPoint .diagonal]

private theorem spinLabels (Q : Tensor) :
    transform Q ∘ ![.inl 0, .inl 0] = ![.inl (0 : Fin 2), .inl 0] := by
  funext i
  fin_cases i <;> rfl

private theorem spinScale (Δ : ℝ) {r : ℝ} (hr : 0 < r) :
    scaling Δ ![.inl 0, .inl 0] r⁻¹ / (r⁻¹)^3 = (r ^ (-2 * Δ) / r^3)⁻¹ := by
  simp only [scaling, dimension, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.inv_rpow hr.le, inv_pow, inv_div]
  rw [show -(Δ + Δ) = -2 * Δ by ring]
  field_simp

private theorem move_pair {Q : Tensor} {v : Point 2} {r : ℝ} (hr : 0 < r)
    (hv : Q *ᵥ v = r • rayPoint .diagonal) :
    move Q 0 r⁻¹ ∘ ![v, -v] = ![rayPoint .diagonal, -rayPoint .diagonal] := by
  funext i
  fin_cases i <;> simp [move, Matrix.mulVec_neg, hv, inv_smul_smul₀ hr.ne']

/-- Transport a single angular limit to a specified antipodal four-point
reading. The exterior radius is independent of the splitting width. -/
theorem pole_limit (hG : G.IsConformal (fun _ => Δ)) {N : Tensor} {s : ℝ → ℝ}
    (hform : ∀ u : Point 2, radius u = 1 → Tendsto (fun h =>
      (axisPair G Δ 0 u h - s h) / (2 * h) ^ 3) (𝓝[>] 0)
        (𝓝 (contraction (vecMulVec u u) N)))
    {v : Point 2} (hv : v ≠ 0) {A Q : Tensor} (hA : A.IsSymm)
    (hQ : Q.transpose * Q = 1) {r q : ℝ} (hr : 0 < r)
    (hv' : Q *ᵥ v = r • rayPoint .diagonal)
    (hframe : Q * A * Q.transpose = q • polarization .diagonal) (B : ℝ) :
    Tendsto (pole G Δ B v A) (𝓝[>] 0)
      (𝓝 ((charge Δ B * contraction (polarization .diagonal) N) * q * (r ^ (-2 * Δ) / r^3))) := by
  have hx : Function.Injective (Fin.cons (0 : Point 2) ![v, -v]) :=
    injective_three hv.symm (neg_ne_zero.mpr hv).symm (fun e => hv (neg_eq_self.mp e.symm))
  have hlim := (angular_limit hform A Q hQ).const_mul (charge Δ B)
  rw [sample_rotate A N Q hA hQ, hframe] at hlim
  have he : sample (q • polarization .diagonal) (fun u => contraction (vecMulVec u u) N) =
      q * contraction (polarization .diagonal) N := by
    have hh : sample (polarization .diagonal) (fun u => contraction (vecMulVec u u) N) =
        contraction (polarization .diagonal) N := by
      rw [sample_form _ N (polarization_symm _), polarization_trace, zero_div, zero_smul, sub_zero]
    rw [← hh]
    simp only [sample, weight_smul, Finset.mul_sum, mul_assoc]
  rw [he, mul_comm q, ← mul_assoc] at hlim
  have hp := (hlim.comp (UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr hr))).mul_const
      (r ^ (-2 * Δ) / r^3)
  have hs (i : Fin 2) :
      Similar G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) ![.inl 0, .inl 0])) :=
    fun y hy => (hG.primary _ _ y hy).1
  have hsim := similar_read hs hx hQ 0 (inv_pos.mpr hr) A B
  have ho : move Q 0 r⁻¹ 0 = 0 := by simp [move]
  simp only [spinLabels, move_pair hr hv', ho, spinScale Δ hr] at hsim
  apply hp.congr'
  filter_upwards [hsim] with h hh
  simp only [Function.comp_apply, axisPair, pole, hh]
  have hz : r ^ (-2 * Δ) / r^3 ≠ 0 := by positivity
  field_simp

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
