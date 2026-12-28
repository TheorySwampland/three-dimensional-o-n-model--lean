module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sparse

/-!
# Integrating the active-site inequality
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

variable {d : ℕ} {C L M : ℝ}

def singles (d r : ℕ) (X : Observable) : Observable :=
  fun σ => ∑ u ∈ box d, sample r X u σ

def doubles (d r : ℕ) (X : Observable) : Observable :=
  fun σ => ∑ u ∈ box d, ∑ v ∈ (box d).erase u, sample r X u σ * sample r X v σ

theorem Test.singles (hX : Test r X P) (d : ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable (singles d r X) ν.toMeasure :=
  integrable_finsetSum _ fun u _ => (hX.sample u).integrable ν

theorem Test.doubles (hX : Test r X P) (d : ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable (doubles d r X) ν.toMeasure :=
  integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    ((hX.sample u).mul (hX.sample v)).integrable ν

theorem singles_le (hC : 0 < C) (hc : Price r C) (hr : 0 < r)
    (hX : Test r X P) (hM : moment r X ≤ M^6) (d : ℕ) :
    (∫ σ, singles d r X σ ∂(freeCube (2*(width d*r))).toMeasure) ≤
      count d * (C * M^6) := by
  unfold singles
  rw [integral_finsetSum _ (fun i _ => (hX.sample i).integrable _), count, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ hu =>
    (single hC hc hr hX hu).trans (mul_le_mul_of_nonneg_left hM hC.le)

theorem moment_nonneg (r : ℕ) (X : Observable) : 0 ≤ moment r X :=
  integral_nonneg fun _ => by positivity

theorem doubles_le (hC : 0 < C) (hc : Price r C) (hr : 0 < r)
    (hX : Test r X P) (hM : moment r X ≤ M^6) (d : ℕ) :
    (∫ σ, doubles d r X σ ∂(freeCube (2*(width d*r))).toMeasure) ≤
      count d ^ 2 * (C^2 * (M^6)^2) := by
  let ν := freeCube (2*(width d*r))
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

theorem sparse_point (d r : ℕ) (X : Observable) (hL : 0 < L) (σ : SpinConfiguration 2) :
    |sparse d r (tail L X) σ| ^ 6 ≤ (count d)⁻¹ ^ 6 *
      (singles d r X σ + ((count d)^6 / L^6) * doubles d r X σ) := by
  rw [sparse_apply, abs_mul, abs_of_pos (inv_pos.mpr (count_pos d)), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine active (box d) ⟨0, origin_mem _⟩ (fun u => shift (cell r u) X σ)
    (fun u => shift (cell r u) (tail L X) σ) hL
    (fun _ _ => tail_le _ _ _) ?_
  intro u _ h
  have hh : L < |shift (cell r u) X σ| := by
    by_contra! hn
    apply h
    simp only [shift, Function.comp_apply, tail] at hn ⊢
    rw [ite_eq_right (not_lt.mpr hn)]
  exact hh.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
