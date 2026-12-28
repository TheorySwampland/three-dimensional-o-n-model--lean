module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Envelope

/-!
# Transferring convexity to the discrete angular envelope

The inequalities in magnetic order arise before the Fourier cutoff.
The cutoff controls each coefficient and, in the other direction, the
height at that order is controlled by the common bound on the modes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

variable {N C b : ℝ} {U : ℕ → Family} {L : ℕ → ℝ → ℝ}

/-- Comparison in both directions between the logarithmic height and
all retained angular modes. The vacuum (order zero) uses no modes. -/
structure Comparison (U : ℕ → Family) (L : ℕ → ℝ → ℝ) (N C : ℝ) : Prop where
  empty : U 0 = ∅
  modes : ∀ j : ℕ, (j : ℝ) ≤ N → ∀ b ∈ Icc 0 (N^16), ∀ a ∈ U j,
    CoeffBound N b (L j b + C*N^2) a
  height : ∀ j : ℕ, (j : ℝ) ≤ N → ∀ b ∈ Icc 0 (N^16), ∀ H : ℝ, 0 ≤ H →
    (∀ a ∈ U j, CoeffBound N b H a) → L j b ≤ H + C*N^2

variable {j : ℕ}

theorem Comparison.bounded (hc : Comparison U L N C) (hl : DoubleConvex L N C)
    (hC : 0 ≤ C) (hj : (j : ℝ) ≤ N) : Bounded N (U j) := by
  have hb : (0 : ℝ) ∈ Icc 0 (N^16) := ⟨le_rfl, by positivity⟩
  exact ⟨_, add_nonneg (hl.nonneg j hj 0 hb) (by positivity), hc.modes j hj 0 hb⟩

theorem Comparison.close (hc : Comparison U L N C) (hl : DoubleConvex L N C)
    (hC : 0 ≤ C) (hj : (j : ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) :
    level N (U j) b ≤ L j b + C*N^2 ∧ L j b ≤ level N (U j) b + C*N^2 := by
  have hf := hc.bounded hl hC hj
  exact ⟨level_le hb (add_nonneg (hl.nonneg j hj b hb) (by positivity)) (hc.modes j hj b hb),
    hc.height j hj b hb _ (hf.nonneg b) fun _ ha => hf.coeff ha b⟩

private theorem previous (h : (j : ℝ) ≤ N) : ((j-1 : ℕ) : ℝ) ≤ N :=
  (Nat.cast_le.mpr (Nat.sub_le _ _)).trans h

theorem Comparison.doubleConvex (hc : Comparison U L N C) (hl : DoubleConvex L N C)
    (hC : 0 ≤ C) : DoubleConvex (fun j => level N (U j)) N (5*C) where
  zero b hb := by rw [hc.empty]; exact level_empty hb
  nonneg _ hj b _ := (hc.bounded hl hC hj).nonneg b
  initial j hj := by
    have h0 : (0 : ℝ) ∈ Icc 0 (N^16) := ⟨le_rfl, by positivity⟩
    linarith only [(hc.close hl hC hj h0).1, hl.initial j hj, mul_nonneg hC (sq_nonneg N)]
  middle j hj hj' b hb := by
    have h₁ : (j : ℝ) ≤ N := by linarith only [hj']
    have h₂ : ((j+1 : ℕ) : ℝ) ≤ N := by simpa using hj'
    linarith only [(hc.close hl hC h₁ hb).1, hl.middle j hj hj' b hb,
      (hc.close hl hC (previous h₁) hb).2, (hc.close hl hC h₂ hb).2]
  step j hj hj' b hb := by
    linarith only [(hc.close hl hC hj' hb).1, hl.step j hj hj' b hb,
      (hc.close hl hC (previous hj') hb).2, mul_nonneg hC (sq_nonneg N)]

/-- The coefficient estimate at the specific height used for the real trace. -/
theorem Comparison.at_height (hc : Comparison U L N C) (hl : DoubleConvex L N C)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hj : (j : ℝ) ≤ N)
    (hb : level N (U j) (N^8) ≤ N^8) {a : ℤ → ℂ} (ha : a ∈ U j) :
    CoeffBound N (N^8) (N^8 + N^7) a := by
  intro k hk
  exact ((hc.bounded hl hC hj).coeff ha _ k hk).trans
    (Real.exp_le_exp.mpr (hb.trans (le_add_of_nonneg_right (by positivity))))

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
