module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Raised
import Mathlib.Tactic

/-! The common linear contribution and the quadratic charge of one replica. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Angular

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b : ℝ} {d : V → ℝ}

def copyLine (u v : E → V) (J : E → ℝ) (b : ℝ) (d : V → ℝ) (σ : ℝ)
    (A z p : V → ℝ) : ℝ :=
  (∑ i, firstSlope u v J b d z i * p i) + (∑ i, secondSlope u v J b d z i * p i) +
    ∑ i, noiseSlope b (d i) σ (A i) (z i) * p i

def baseRate (D b d σ A z : ℝ) : ℝ := 2 * D ^ 2 * scale b ^ 2 + noiseRate b d σ A z

def copyError (D b : ℝ) (d : V → ℝ) (σ : ℝ) (A z p : V → ℝ) : ℝ :=
  ∑ i, baseRate D b (d i) σ (A i) (z i) * p i ^ 2

theorem copyLine_smul (u v : E → V) (J : E → ℝ) (b : ℝ) (d : V → ℝ) (σ : ℝ)
    (A z p : V → ℝ) (r : ℝ) :
    copyLine u v J b d σ A z (r • p) = r * copyLine u v J b d σ A z p := by
  simp only [copyLine, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq V] in
theorem copyError_smul (D b : ℝ) (d : V → ℝ) (σ : ℝ) (A z p : V → ℝ) (r : ℝ) :
    copyError D b d σ A z (r • p) = r ^ 2 * copyError D b d σ A z p := by
  simp only [copyError, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq V] in
theorem copyError_nonneg (D : ℝ) (hb : 0 < b) (d : V → ℝ) (σ : ℝ) (A z p : V → ℝ) :
    0 ≤ copyError D b d σ A z p := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (add_nonneg (by positivity) (noiseRate_nonneg hb _ _ _ _)) (sq_nonneg _)

omit [DecidableEq V] in
private theorem copyError_eq (D b : ℝ) (d : V → ℝ) (σ : ℝ) (A z p : V → ℝ) :
    copyError D b d σ A z p =
      2 * (∑ i, D ^ 2 * scale b ^ 2 * p i ^ 2) + ∑ i, noiseRate b (d i) σ (A i) (z i) * p i ^ 2 := by
  rw [copyError, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold baseRate
  ring

omit [DecidableEq V] in
private theorem noise_sum (hb : 0 < b) (hd : Split.Box d) (σ : ℝ) (A z p : V → ℝ) :
    (∑ i, noiseSlope b (d i) σ (A i) (z i) * p i) -
      (∑ i, noiseRate b (d i) σ (A i) (z i) * p i ^ 2) ≤
      (∑ i, noise b (d i) σ (A i) ((z + p) i)) - ∑ i, noise b (d i) σ (A i) (z i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => noise_tangent hb (hd.pos i) σ _ _ _

theorem logCopy_tangent (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : ℝ) (A z p : V → ℝ) :
    copyLine u v J b d σ A z p - copyError D b d σ A z p ≤
      logCopy u v J b d σ A (z + p) - logCopy u v J b d σ A z := by
  have h₁ := first_tangent h hb hd z p
  have h₂ := second_tangent h hb hd z p
  rw [Finset.sum_sub_distrib] at h₁ h₂
  rw [copyLine, copyError_eq, logCopy, logCopy]
  linarith only [h₁, h₂, noise_sum hb hd σ A z p]

theorem logCopy_raised_tangent (h : Network u v J D) (t : E → ℝ) (hb : 0 < b)
    (hd : Split.Box d) (B : Finset V) (σ : ℝ) (A z p : V → ℝ) :
    let x := decode b d z
    copyLine u v J b d σ A z p - copyError D b d σ A z p +
      testLine u v J t b d B x p - raisedError u v J t b d B x p - exceptional D B p ≤
      Amplify.A u v J t d B (decode b d (z + p)) +
        (logCopy u v J b d σ A (z + p) - logCopy u v J b d σ A z) := by
  have h₁ := raised_tangent h t hb hd B z p
  have h₂ := second_tangent h hb hd z p
  have h₃ := Amplify.A_nonneg h t B (decode_mem_Icc hb hd z)
  have h₄ : 0 ≤ ∑ i, D ^ 2 * scale b ^ 2 * p i ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  rw [Finset.sum_sub_distrib] at h₂
  dsimp only at h₁ ⊢
  rw [copyLine, copyError_eq, logCopy, logCopy]
  unfold Amplify.A at h₃ ⊢
  linarith only [h₁, h₂, h₃, h₄, noise_sum hb hd σ A z p]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
