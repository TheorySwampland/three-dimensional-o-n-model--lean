module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Sparse

/-! Diagonal and off-diagonal terms of the sparse average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

variable {d : ℕ} {C L M : ℝ}

theorem singles_le [Coupling β] (hC : 0 < C) (hc : Price β r C) (hr : 0 < r)
    (hX : Test r X P) (hM : moment β r X ≤ M^6) (d : ℕ) :
    (∫ σ, singles d r X σ ∂(freeCube β (2*(width d*r))).toMeasure) ≤
      count d * (C * M^6) := by
  unfold singles
  rw [integral_finsetSum _ (fun i _ => (hX.sample i).integrable _), count, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ hu =>
    (single hC hc hr hX hu).trans (mul_le_mul_of_nonneg_left hM hC.le)

theorem moment_nonneg (r : ℕ) (X : Observable) : 0 ≤ moment β r X :=
  integral_nonneg fun _ => by positivity

theorem doubles_le [Coupling β] (hC : 0 < C) (hc : Price β r C) (hr : 0 < r)
    (hX : Test r X P) (hM : moment β r X ≤ M^6) (d : ℕ) :
    (∫ σ, doubles d r X σ ∂(freeCube β (2*(width d*r))).toMeasure) ≤
      count d ^ 2 * (C^2 * (M^6)^2) := by
  let ν := freeCube β (2*(width d*r))
  have hi (u v : Site) := ((hX.sample u).mul (hX.sample v)).integrable ν
  unfold doubles
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  rw [sq (count d), mul_assoc, count, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun u hu => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  have hcard : (((box d).erase u).card : ℝ) ≤ ((box d).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
  refine (Finset.sum_le_card_nsmul _ _ (C^2 * (M^6)^2) ?_).trans ?_
  · intro v hv
    obtain ⟨hvu, hv'⟩ := Finset.mem_erase.mp hv
    exact (double hC hc hr hX hu hv' (Ne.symm hvu)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (moment_nonneg r X) hM 2) (sq_nonneg _))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
