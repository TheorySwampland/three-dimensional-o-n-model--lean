module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Block.Covariance
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Block compression from uniform covariance row continuity
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block

open Matrix MeasureTheory
open Gaussian (Table Frame)

variable {I J : Type} [Fintype I] [Fintype J]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I}

omit [Fintype I] in
theorem average {s : Finset I} (hs : 0 < s.card) (f : I → Table J) {D : ℝ}
    (hd : ∀ i ∈ s, ∑ j, (f i j)^2 ≤ D) :
    (∑ j, ((s.card:ℝ)⁻¹ * ∑ i ∈ s, f i j)^2) ≤ D := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs
  have he : (∑ j, (∑ i ∈ s, f i j)^2) ≤ s.card * (s.card * D) := by
    refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i j))).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ hn.le
    exact (Finset.sum_le_sum hd).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  simp only [mul_pow, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by field_simp)

omit [Fintype I] [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem row_comm (S U : Ω → Table I) (μ : Measure Ω) (i j : I) :
    row μ S U i j = row μ U S j i := by
  unfold row
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

namespace Partition

variable [DecidableEq J] (P : Partition I J)

omit [SecondCountableTopology Ω] in
theorem row_formula (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Continuous S) (i j : I) :
    row μ (fun ω => clear P.frame (S ω)) S i j = row μ S S i j -
      P.weight (P.tag i)^2 * ∑ k ∈ P.cell (P.tag i), row μ S S k j := by
  rw [row_comm, row_clear_right P.frame μ hS hS j, clear, Pi.sub_apply]
  change row μ S S j i - ((P.matrix * P.matrixᵀ) *ᵥ row μ S S j) i = _
  rw [P.project,row_comm S S μ j i]
  exact congrArg (fun t => row μ S S i j - P.weight (P.tag i)^2 * t)
    (Finset.sum_congr rfl fun k _ => row_comm S S μ j k)

omit [SecondCountableTopology Ω] in
theorem active (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Continuous S)
    {i : I} (hi : P.keep (P.tag i)) (j : I) :
    row μ (fun ω => clear P.frame (S ω)) S i j =
      ((P.cell (P.tag i)).card:ℝ)⁻¹ *
        ∑ k ∈ P.cell (P.tag i), (row μ S S i j - row μ S S k j) := by
  have hp : 0 < (P.cell (P.tag i)).card :=
    Finset.card_pos.mpr ⟨i,P.mem_cell.mpr rfl⟩
  rw [P.row_formula μ hS,P.weight_sq,ite_eq_left hi,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ (by positivity :
      ((P.cell (P.tag i)).card:ℝ) ≠ 0)]

def missing : Finset I := Finset.univ.filter fun i => ¬ P.keep (P.tag i)

theorem residual_bound (hS : Continuous S) {D d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ i, (∑ j, row μ S S i j ^ 2) ≤ D)
    (hm : ∀ i k, P.tag i = P.tag k →
      (∑ j, (row μ S S i j - row μ S S k j)^2) ≤ d) :
    Gaussian.residual μ S (P.frame.project S) ≤ Fintype.card I * d + P.missing.card * D := by
  refine (residual_rows P.frame μ hS).trans ?_
  have he (i : I) :
      (∑ j, row μ (fun ω => clear P.frame (S ω)) S i j ^ 2) ≤
        d + if ¬ P.keep (P.tag i) then D else 0 := by
    by_cases hi : P.keep (P.tag i)
    · rw [ite_eq_right (not_not.mpr hi),add_zero]
      simp_rw [P.active μ hS hi]
      have hp := Finset.card_pos.mpr (show (P.cell (P.tag i)).Nonempty from
        ⟨i,P.mem_cell.mpr rfl⟩)
      exact average hp (fun k j => row μ S S i j - row μ S S k j) fun k hk =>
        hm i k (P.mem_cell.mp hk).symm
    · simp only [P.row_formula μ hS,P.weight_sq,ite_eq_right hi,zero_mul,sub_zero,
        ite_eq_left hi]
      exact (hu i).trans (le_add_of_nonneg_left hd)
  refine (Finset.sum_le_sum fun i _ => he i).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
  rfl

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block
end
