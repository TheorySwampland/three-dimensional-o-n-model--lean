module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Envelope

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Estimate the logarithm at the first separated magnetic scale. The
inverse distance remainder is integrated by a weighted square inequality. -/

variable {n : ℕ} {i j : Fin n} {L : Fin n → Set (Point 2)} {Δ d : ℝ}

def penalty (d : ℝ) : ℝ := 1 + |Real.log d|

theorem one_le_penalty (d : ℝ) : 1 ≤ penalty d := le_add_of_nonneg_right (abs_nonneg _)

theorem penalty_pos (d : ℝ) : 0 < penalty d := one_pos.trans_le (one_le_penalty d)

def loss (i : Fin n) (d : ℝ) (y : Config 2 n) : ℝ :=
  penalty d + d * Real.sqrt (envelope 1 i y)

theorem loss_one (i : Fin n) (hd : 0 < d) (y : Config 2 n) : 1 ≤ loss i d y :=
  (one_le_penalty d).trans (le_add_of_nonneg_right (mul_nonneg hd.le (Real.sqrt_nonneg _)))

def major (Δ : ℝ) (i : Fin n) (d : ℝ) (y : Config 2 n) : ℝ :=
  penalty d * envelope Δ i y +
    d^(2*Δ) * (sqConst n * envelope (2*Δ) i y) +
    d^(2-2*Δ) * envelope 1 i y

theorem major_nonneg (Δ : ℝ) (i : Fin n) (hd : 0 < d) (y : Config 2 n) :
    0 ≤ major Δ i d y := by
  have hP := penalty_pos d
  have hC := sqConst_nonneg n
  have h₁ := envelope_nonneg Δ i y
  have h₂ := envelope_nonneg (2*Δ) i y
  have h₃ := envelope_nonneg 1 i y
  unfold major
  positivity

private theorem weighted_pair (α : ℝ) (hd : 0 < d) (a b : ℝ) (hb : 0 ≤ b) :
    d * Real.sqrt b * a ≤ d^(2*α) * a^2 + d^(2-2*α) * b := by
  let u := d^α * a
  let v := d^(1-α) * Real.sqrt b
  have hu : u^2 = d^(2*α) * a^2 := by
    unfold u
    rw [mul_pow, two_mul, Real.rpow_add hd, sq (d^α)]
  have hv : v^2 = d^(2-2*α) * b := by
    unfold v
    rw [mul_pow, Real.sq_sqrt hb, sq, ← Real.rpow_add hd,
      show (1-α) + (1-α) = 2-2*α by ring]
  have he : d * Real.sqrt b * a = u * v := by
    have hm : d^α * d^(1-α) = d := by
      rw [← Real.rpow_add hd, show α+(1-α) = 1 by ring, Real.rpow_one]
    unfold u v
    rw [mul_mul_mul_comm, hm]
    ring
  rw [he, ← hu, ← hv]
  nlinarith only [sq_nonneg (u-v), sq_nonneg u, sq_nonneg v]

theorem loss_le_major (Δ : ℝ) (i : Fin n) (hd : 0 < d) (y : Config 2 n) :
    loss i d y * envelope Δ i y ≤ major Δ i d y := by
  rw [loss, add_mul, major, add_assoc]
  refine add_le_add le_rfl ((weighted_pair Δ hd _ _ (envelope_nonneg 1 i y)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (envelope_sq Δ i y)
    (Real.rpow_nonneg hd.le _)) le_rfl

theorem major_integral (hΔ : 0 < Δ) (hu : Δ < 3/4) (hL : ∀ k, volume (L k) ≠ ⊤)
    (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → 4*d ≤ 1 → ∀ x : Point 2,
      IntegrableOn (major Δ i d) (box L i j x d) ∧
      (∫ y in box L i j x d, major Δ i d y) ≤ C * d^(6-2*Δ) * penalty d := by
  obtain ⟨A,hA,ha⟩ := envelope_box hΔ (by linarith) hL hij
  obtain ⟨B,hB,hb⟩ := envelope_box (Δ := 2*Δ) (by positivity) (by linarith) hL hij
  obtain ⟨D,hD,hd'⟩ := envelope_box one_pos (by norm_num) hL hij
  have hs := sqConst_nonneg n
  refine ⟨A + sqConst n * B + D, by positivity, fun d hd hd₁ x => ?_⟩
  obtain ⟨ia,ea⟩ := ha d hd hd₁ x
  obtain ⟨ib,eb⟩ := hb d hd hd₁ x
  obtain ⟨ic,ec⟩ := hd' d hd hd₁ x
  unfold IntegrableOn at ia ib ic
  have i₁ := ia.const_mul (penalty d)

  have i₂ := (ib.const_mul (sqConst n)).const_mul (d^(2*Δ))
  have i₃ := ic.const_mul (d^(2-2*Δ))
  refine ⟨(i₁.add i₂).add i₃,?_⟩
  unfold major
  have i₁₂ := i₁.add i₂
  simp only [Pi.add_def] at i₁₂
  rw [integral_add i₁₂ i₃, integral_add i₁ i₂]
  simp only [integral_const_mul]
  have hp := penalty_pos d
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ea hp.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eb hs)
      (Real.rpow_nonneg hd.le _)))
    (mul_le_mul_of_nonneg_left ec (Real.rpow_nonneg hd.le _))).trans ?_
  have hb' : d^(2*Δ) * d^(6-2*(2*Δ)) = d^(6-2*Δ) := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  have he' : d^(2-2*Δ) * d^(6-2*(1:ℝ)) = d^(6-2*Δ) := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  have hi := le_mul_of_one_le_right (by positivity :
    0 ≤ (sqConst n * B + D) * d^(6-2*Δ)) (one_le_penalty d)
  linear_combination hi + sqConst n * B * hb' + D * he'

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
