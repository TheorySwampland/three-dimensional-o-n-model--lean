module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring a mirror bound to a free prediction

The transfer starts at a fixed multiple of the support. This lemma
keeps the initial free prediction separate from the mirror bound so
the two estimates can have different powers of the cutoff.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {L r : ℕ} {t D ε B R K H q p F : ℝ}

theorem weighted_transfer
    (hε : 0 < ε) (ht : 0 < t) (hD : 1 ≤ D) (hK : 0 < K)
    (hH : 0 < H) (hR : 0 < R) (hp : 0 ≤ p) (hF : 0 < F)
    (hL : 0 < L) (hr : 0 < r) (hr' : (r : ℝ) ≤ R * (L * t * D))
    (hz : prediction X r ≤ K * ((L : ℝ) * t)⁻¹ ^ 3 * D ^ q)
    (hB : B ≤ t ^ (3 + ε))
    (ha : t ^ ε * D ^ (q + (3 + ε)) ≤ t ^ (ε / 2))
    (hb : t ^ ε * D ^ (p + (3 + ε)) ≤ t ^ (ε / 2))
    (hm : ∀ s : ℕ, 2 * r ≤ s → s ≤ L → Shell.mirror ν X s ≤
      H * ((L : ℝ) * t)⁻¹ ^ 3 * (B + D ^ p * (L * t * D / s) ^ (3 + ε)))
    (hu : ∀ A : ℝ, 0 ≤ A →
      (∀ s : ℕ, 2 * r ≤ s → s ≤ L → (s : ℝ) ^ (3 + ε) * Shell.mirror ν X s ≤ A) →
      (L : ℝ) ^ (3 + ε) * prediction X L ≤ F * ((r : ℝ) ^ (3 + ε) * prediction X r + A)) :
    (L : ℝ) ^ 3 * prediction X L ≤
      F * (R ^ (3 + ε) * K + 2 * H) * t ^ (ε / 2) := by
  have hℓ : 0 < (L : ℝ) := by positivity
  have hD' := zero_lt_one.trans_le hD
  have ih : (r : ℝ) ^ (3 + ε) * prediction X r ≤
      (L : ℝ) ^ ε * (R ^ (3 + ε) * K * t ^ (ε / 2)) := by
    refine (initial_weight hℓ ht hD' hε hK hR (Nat.cast_nonneg _) hr' hz).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity))
      (by positivity)
  have jh (s : ℕ) (hs : 2 * r ≤ s) (hs' : s ≤ L) :
      (s : ℝ) ^ (3 + ε) * Shell.mirror ν X s ≤
        (L : ℝ) ^ ε * (2 * H * t ^ (ε / 2)) := by
    have hs₀ : 0 < s := by omega
    refine (mirror_weight hℓ ht hD hε hH hp (Nat.cast_pos.mpr hs₀)
      (Nat.cast_le.mpr hs') hB (hm s hs hs')).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
      (by positivity)
  have h := hu _ (by positivity) jh
  rw [Real.rpow_add hℓ, show (L : ℝ) ^ (3 : ℝ) = (L : ℝ) ^ 3 by norm_cast] at h
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hℓ ε)
  rw [← mul_assoc, mul_comm ((L : ℝ) ^ ε)]
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left ih _) hF.le).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
