module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import MaximalCorrelation.TwoBlock
import MaximalCorrelation.Transfer
import Mathlib.Tactic.Linarith

/-! Parallel coordinate mirrors for real observables. The transfer
estimate acts on covariances. Restoring the product of the means handles
observables of arbitrary charge, including neutral ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {A B : Set Site}
  {F G : SpinConfiguration N → ℝ} {k j : ℤ}

/-- Add two Cauchy–Schwarz bounds without dividing by a diagonal term. -/
theorem add_sq_le {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a * b) (hy : y^2 ≤ c * d) : (x + y)^2 ≤ (a + c) * (b + d) := by
  have h : (2 * x * y)^2 ≤ (a * d + c * b)^2 := by
    nlinarith only [sq_nonneg (a * d - c * b), mul_le_mul hx hy (sq_nonneg y)
      (mul_nonneg ha hb)]
  have h' := le_of_sq_le_sq h (add_nonneg (mul_nonneg ha hd) (mul_nonneg hc hb))
  nlinarith only [h', hx, hy]

private theorem mirror_maps (n : Normal) (hAs : A ⊆ {x | n.ht x ≤ k}) :
    Set.MapsTo (n.mirror k) A {x | k ≤ n.ht x} := by
  intro x hx
  change k ≤ n.ht (n.mirror k x)
  have h : n.ht x ≤ k := hAs hx
  rw [n.ht_mirror]
  omega

private theorem cov_nonneg_left (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (hA : A.Finite) (hAs : A ⊆ {x | n.ht x ≤ k}) (hF : IsLocalL2 ν.toMeasure A F) :
    0 ≤ covariance F (fun σ => F (σ ∘ n.mirror k)) ν.toMeasure := by
  have ht := n.mirror_preserving hr k
  have h := (n.mirror_positive hr k).covariance_nonneg ht (hA.image _)
    (mirror_maps n hAs).image_subset (hF.pullback ht)
  have he : (fun σ : SpinConfiguration N => F ((σ ∘ n.mirror k) ∘ n.mirror k)) = F := by
    funext σ
    exact congrArg F (funext fun x => congrArg σ (n.mirror_involutive k x))
  rw [he, covariance_comm] at h
  exact h

private theorem cov_mono_right (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (hk : k ≤ j) (hB : B.Finite) (hBs : B ⊆ {x | j ≤ n.ht x})
    (hG : IsLocalL2 ν.toMeasure B G) :
    covariance G (fun σ => G (σ ∘ n.mirror k)) ν.toMeasure ≤
      covariance G (fun σ => G (σ ∘ n.mirror j)) ν.toMeasure := by
  have h := n.pair_antitone hr hB hBs hG (Nat.zero_le (j-k).toNat)
  rwa [Normal.pair, Normal.pair, Nat.cast_zero, sub_zero,
    show j - (↑(j-k).toNat : ℤ) = k by omega] at h

private theorem mirror_integral (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (k : ℤ) (hF : MemLp F 2 ν.toMeasure) :
    (∫ σ, F σ * F (σ ∘ n.mirror k) ∂ν.toMeasure) =
      covariance F (fun σ => F (σ ∘ n.mirror k)) ν.toMeasure +
      (∫ σ, F σ ∂ν.toMeasure)^2 := by
  have ht := n.mirror_preserving hr k
  have he : (∫ σ, F (σ ∘ n.mirror k) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
    rw [← integral_map ht.aemeasurable, ht.map_eq]
    rw [ht.map_eq]
    exact hF.aestronglyMeasurable
  have hF' : MemLp (fun σ => F (σ ∘ n.mirror k)) 2 ν.toMeasure :=
    hF.comp_measurePreserving ht
  rw [covariance_eq_sub hF hF', he, sq, sub_add_cancel]
  rfl

/-- The raw real pairing with the reflected function is nonnegative on either side. -/
theorem scalar_nonneg (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (hA : A.Finite) (hAs : A ⊆ {x | n.ht x ≤ k} ∨ A ⊆ {x | k ≤ n.ht x})
    (hF : IsLocalL2 ν.toMeasure A F) :
    0 ≤ ∫ σ, F σ * F (σ ∘ n.mirror k) ∂ν.toMeasure := by
  rw [mirror_integral hr n k hF.memLp]
  refine add_nonneg ?_ (sq_nonneg _)
  rcases hAs with h | h
  · exact cov_nonneg_left hr n hA h hF
  · exact (n.mirror_positive hr k).covariance_nonneg (n.mirror_preserving hr k) hA h hF

/-- At the first mirror use reflection positivity. The diagonal for the
right observable increases when the mirror moves up to the second level. -/
theorem scalar_sq_le (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (hk : k ≤ j) (hA : A.Finite) (hAs : A ⊆ {x | n.ht x ≤ k})
    (hB : B.Finite) (hBs : B ⊆ {x | j ≤ n.ht x})
    (hF : IsLocalL2 ν.toMeasure A F) (hG : IsLocalL2 ν.toMeasure B G) :
    (∫ σ, F σ * G σ ∂ν.toMeasure)^2 ≤
      (∫ σ, F σ * F (σ ∘ n.mirror k) ∂ν.toMeasure) *
        (∫ σ, G σ * G (σ ∘ n.mirror j) ∂ν.toMeasure) := by
  have hleft := cov_nonneg_left hr n hA hAs hF
  have hright := (n.mirror_positive hr j).covariance_nonneg
    (n.mirror_preserving hr j) hB hBs hG
  have h := (n.mirror_positive hr k).covariance_sq_le_of_opposite
    (n.mirror_preserving hr k) (n.mirror_involutive k) hB
    (fun _ hx => hk.trans (hBs hx)) hA (mirror_maps n hAs) hG hF
  rw [covariance_comm G F, mul_comm] at h
  have hcov := h.trans (mul_le_mul_of_nonneg_left (cov_mono_right hr n hk hB hBs hG) hleft)
  have he : (∫ σ, F σ * G σ ∂ν.toMeasure) =
      covariance F G ν.toMeasure + (∫ σ, F σ ∂ν.toMeasure) * ∫ σ, G σ ∂ν.toMeasure := by
    rw [covariance_eq_sub hF.memLp hG.memLp, sub_add_cancel]
    rfl
  rw [he, mirror_integral hr n k hF.memLp, mirror_integral hr n j hG.memLp]
  exact add_sq_le hleft hright (sq_nonneg _) (sq_nonneg _) hcov (mul_pow _ _ 2).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
end
