module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan

/-! # The uniform local bound for Gaussian plans -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : Law} {a B D K ℓ M : ℝ} {P : Plan} {r : ℕ}

private theorem simplify_cost (h : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hM : 1 ≤ M) :
    K * ℓ⁻¹ ^ 3 * (2 * cost a B M P.I (signalMoment a B)) ≤
      localPrice a B D K * ℓ⁻¹ ^ 3 * M ^ 24 / 96 := by
  have hh := pow_le_pow_left₀ (dimension_pos P.I).le h.channels 7
  have hs := scorePrice_pos ha hB
  have ht := signalMoment_pos ha hB
  have hu := noiseMoment_nonneg
  unfold cost factor localPrice
  have hp := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ K * ℓ⁻¹ ^ 3 * 2 * scorePrice a B * M ^ 3 * 5 ^ 3 *
      (1 + signalMoment a B + noiseMoment))
  exact le_trans (le_of_eq (by ring)) (le_trans hp (le_of_eq (by ring)))

theorem Plan.Valid.local_bound (h : P.Valid ν M a B D r)
    (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hK : 0 < K) (hℓ : 0 < ℓ) :
    Local ν (P.value ν ℓ M K) r (localPrice a B D K * ℓ⁻¹ ^ 3 * M ^ 24) := by
  have hl := local_tensor hν fun c =>
    (h.controlled ha hB hM hK.le hℓ c).mono (simplify_cost h ha hB hK hℓ hM)
  rw [show 96 * (localPrice a B D K * ℓ⁻¹ ^ 3 * M ^ 24 / 96) =
    localPrice a B D K * ℓ⁻¹ ^ 3 * M ^ 24 by ring] at hl
  exact hl

/-- At most cubic growth of the number of windows makes the fixed power
24 sufficient. The mesh may vary at an arbitrary rate. -/
theorem localBound_of_plan (hν : IsFreeBoundaryState betaChi ν)
    {h : ℕ → ℝ} {A C : ℝ} {F : ℝ → ℝ → Plan}
    (ha : 0 < a) (hB : 1 ≤ B) (hK : 0 < K)
    (hv : ∀ᶠ n in atTop, 0 < length h n ∧ 1 ≤ depth A (h n) ∧
      (F (length h n) (depth A (h n))).Valid ν (depth A (h n)) a B D
        (reportRadius h C A n)) :
    LocalBound ν (network ν K F) h A C (localPrice a B D K) 24 := by
  filter_upwards [hv] with n hn
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hn.2.2.local_bound hν ha hB hn.2.1 hK hn.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
