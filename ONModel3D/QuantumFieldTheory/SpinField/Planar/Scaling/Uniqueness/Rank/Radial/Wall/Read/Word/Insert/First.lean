module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Definition

/-! The first insertion subtracts the measured price of the inserted
word. The price condition controls this term after summing over the base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Thermal.Infrared
open Critical NonGaussian
open NonGaussian.Dipole (corr)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset

variable {ν : Thermal.Bond.State} {B P : Replica.Table} {C : ℝ}

theorem adjust_positive (hP : P.Positive) (hc : Priced ν B P C) : (adjust ν P).Positive := by
  intro k
  change 0 ≤ P.weight k / corr ν (P.word k)
  by_cases hk : P.weight k = 0
  · rw [hk,zero_div]
  exact div_nonneg (hP k) (hc k hk).1.le

theorem first (hP : P.Positive) (hc : Priced ν B P C) {v : Replica.Word → ℝ}
    (hv : ∀ q, 0 ≤ v q) :
    overlap B P v - C * P.read v ≤ B.first (adjust ν P) ν v := by
  simp only [overlap,Replica.Table.read,Replica.Table.first,Replica.Compute.first,
    LinearMap.sum_apply,LinearMap.smul_apply,Replica.Compute.diagonal,smul_eq_mul,
    adjust,Finset.mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : P.weight k = 0
  · simp [hk]
  obtain ⟨hc₀,hc₁⟩ := hc k hk
  have ht := mul_le_mul_of_nonneg_left hc₁
    (mul_nonneg (div_nonneg (hP k) hc₀.le) (hv (P.word k)))
  rw [show P.weight k / corr ν (P.word k) * v (P.word k) * (C * corr ν (P.word k)) =
    C * (P.weight k * v (P.word k)) by field_simp] at ht
  refine le_trans (sub_le_sub_left ht _) ?_
  rw [mul_sum,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by
    unfold Replica.pair
    field_simp)

theorem cosine_response (ν : Thermal.Bond.State) (n : ℕ) (p q : Replica.Word) :
    functional ν n (Replica.cosine p * Replica.cosine q) =
      Replica.Compute.pair (level ν n) p q := by
  rw [Replica.cosine_mul,map_smul,map_add,smul_eq_mul]
  change 1/2 * (response ν n (Replica.cosine (p*q)) +
    response ν n (Replica.cosine (p/q))) = _
  simp only [response_eq,Replica.Compute.pair,level,Pi.smul_apply,smul_eq_mul,Replica.reads]
  ring

theorem overlap_response (ν : Thermal.Bond.State) (n : ℕ) (B P : Replica.Table)
    (X Y : Thermal.Bond.Observable)
    (hX : ∀ σ, X σ = ∑ j, B.weight j * Replica.cosine (B.word j) σ)
    (hY : ∀ σ, Y σ = ∑ j, P.weight j * Replica.cosine (P.word j) σ) :
    overlap B P (level ν n) = response ν n (X*Y) := by
  have he : X*Y = ∑ j, ∑ k, B.weight j • P.weight k •
      (Replica.cosine (B.word j) * Replica.cosine (P.word k)) := by
    ext σ
    simp only [ContinuousMap.mul_apply,hX,hY,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  change _ = functional ν n _
  rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,cosine_response,overlap,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
