module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field

/-! # The eighteenth moment of each differentiated magnetic window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {L c B : ℝ}

def Modest (ν : ProbabilityMeasure Ω) (L : ℝ) (X : Ω → ℝ) : Prop :=
  Integrable (fun ω => |X ω| ^ 18) ν.toMeasure ∧
    (∫ ω, |X ω| ^ 18 ∂ν.toMeasure) ≤ Real.exp (L ^ 3)

structure Moderate (X : Curve ν) (L t : ℝ) : Prop where
  value : Modest ν L (X.val t)
  speed : Modest ν L (X.vel t)
  acceleration : Modest ν L (X.acc t)

theorem Modest.zero (ν : ProbabilityMeasure Ω) (L : ℝ) : Modest ν L (fun _ => 0) := by
  simp [Modest, (Real.exp_pos (L ^ 3)).le]

private theorem factorial_bound (hl : 64 ≤ L) :
    ((18 : ℕ).factorial : ℝ) ≤ Real.exp (L ^ 2) := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ 64 := by norm_num [Nat.factorial]
    _ ≤ Real.exp 1 ^ 64 := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      norm_num
      linarith only [hl, sq_nonneg (L - 1)]

private theorem basic_cost (hl : 64 ≤ L) (hc : 0 < c) (hB : 1 ≤ B)
    (hr : c⁻¹ ≤ Real.exp (L ^ 2)) (hb : B ≤ Real.exp (L ^ 2)) :
    1 + (B + 1) / c ≤ Real.exp (3 * L ^ 2) := by
  have he : 3 ≤ Real.exp (L ^ 2) :=
    le_trans (by linarith only [hl, sq_nonneg (L - 1)]) (Real.add_one_le_exp _)
  have ht := mul_le_mul (add_le_add hb (hB.trans hb)) hr (by positivity)
    (by positivity)
  rw [div_eq_mul_inv]

  calc
    _ ≤ 3 * (Real.exp (L ^ 2)) ^ 2 := by
      linarith only [ht, one_le_pow₀ (show 1 ≤ Real.exp (L ^ 2) by linarith) (n := 2)]
    _ ≤ Real.exp (L ^ 2) * Real.exp (L ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by rw [← pow_succ', ← Real.exp_natCast_mul]; norm_num

theorem moment_bound (hl : 64 ≤ L) (hc : 0 < c) (hB : 1 ≤ B)
    (hr : c⁻¹ ≤ Real.exp (L ^ 2)) (hb : B ≤ Real.exp (L ^ 2)) :
    momentCost c B 18 ≤ Real.exp (L ^ 3) := by
  have ha := basic_cost hl hc hB hr hb
  have hp := zero_lt_one.trans_le hB
  have h₁ : (1 + (B + 1) / c) ^ 18 ≤ Real.exp (54 * L ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) ha _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
    ring
  have h₂ : (18 : ℕ).factorial * B ≤ Real.exp (54 * L ^ 2) := by
    refine (mul_le_mul (factorial_bound hl) hb hp.le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [sq_nonneg L]

  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  have h₃ : 2 ≤ Real.exp (L ^ 2) :=
    le_trans (by linarith only [hl, sq_nonneg (L - 1)]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [Report.power_step hl (show 2 < 3 by decide), sq_nonneg L]

theorem modest_of_control {X : Ω → ℝ} (hl : 64 ≤ L) (hc : 0 < c) (hB : 1 ≤ B)
    (hr : c⁻¹ ≤ Real.exp (L ^ 2)) (hb : B ≤ Real.exp (L ^ 2))
    (h : Controlled ν c B X) : Modest ν L X :=
  ⟨(h.abs_moment hc hB 18).1, (h.abs_moment hc hB 18).2.trans (moment_bound hl hc hB hr hb)⟩

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
