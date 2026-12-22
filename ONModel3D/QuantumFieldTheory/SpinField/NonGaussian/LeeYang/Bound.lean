module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Root
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The paired-root bound in the coefficient limit

The real-rooted approximants supplied by the cone theorem need not be
even term by term. For a largest reciprocal root in absolute value, the
fifth power sum controls the difference between its fourth power and the
sum of all the other fourth powers. When odd coefficients vanish in the
limit this gives the factor of two from pairing opposite roots in
os/gaussian.md (1). No zeros of the limiting transform need be listed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Filter Polynomial
open scoped Topology

/-- Coefficientwise closure. Degrees and the number of roots may grow. -/
def splitClosure : Set (ℕ → ℝ) :=
  closure {c | ∃ p : ℝ[X], p.Splits ∧ p.eval 0 = 1 ∧ c = p.coeff}

private theorem fourth_le {d : ℕ} (r : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h5 : |∑ j, (r j)^5| < δ^5) (l : Fin d) :
    (r l)^4 ≤ (∑ j, (r j)^4)/2 + δ^4 := by
  obtain ⟨i,hi,hm⟩ := Finset.univ.exists_max_image (fun j => |r j|) ⟨l, Finset.mem_univ l⟩
  rw [← Even.pow_abs (by decide : Even 4)]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hm l (Finset.mem_univ _)) 4).trans ?_
  rcases le_or_gt |r i| δ with h | h
  · exact (pow_le_pow_left₀ (abs_nonneg _) h 4).trans (le_add_of_nonneg_left (by positivity))
  let S := Finset.univ.erase i
  have he (n : ℕ) : (∑ j ∈ S, (r j)^n) + (r i)^n = ∑ j, (r j)^n :=
    Finset.sum_erase_add _ _ hi
  have hsmall : |∑ j ∈ S, (r j)^5| ≤ (∑ j ∈ S, (r j)^4) * |r i| := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [pow_succ, abs_mul, abs_of_nonneg (show 0 ≤ (r j)^4 by positivity)]
    exact mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) (by positivity)
  have hbig : |r i|^5 ≤ δ^4 * |r i| + (∑ j ∈ S, (r j)^4) * |r i| := by
    rw [← abs_pow, eq_sub_of_add_eq' (he 5)]
    refine (abs_sub _ _).trans (add_le_add ?_ hsmall)
    rw [pow_succ] at h5
    exact h5.le.trans (mul_le_mul_of_nonneg_left h.le (by positivity))
  rw [pow_succ, ← add_mul] at hbig
  have hle := le_of_mul_le_mul_right hbig (hδ.trans h)
  rw [← he 4, ← Even.pow_abs (by decide : Even 4) (r i)]
  linarith only [hle, show 0 ≤ δ^4 by positivity]

private theorem bound_of_roots {d : ℕ} (r : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h5 : |∑ j, (r j)^5| < δ^5) (k : ℕ) :
    (∑ i, (r i)^(2*k+3+1)) ≤ (∑ i, (r i)^4) * (√((∑ i, (r i)^4)/2 + δ^4))^k := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show 2*k+3+1 = 4+2*k by omega, pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact fourth_le r hδ h5 i)

/-- Even powers of the reciprocal roots are nonnegative in the limit. -/
theorem powerSum_nonneg {c : ℕ → ℝ} (hc : c ∈ splitClosure) (k : ℕ) :
    0 ≤ powerSum c (2*k+1) := by
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_powerSum (2*k+1))) hc
  rintro _ ⟨p,hs,h0,rfl⟩
  obtain ⟨d,r,hr⟩ := powerSum_of_splits hs h0
  change 0 ≤ powerSum p.coeff _
  rw [hr, show 2*k+1+1 = 2*(k+1) by omega]
  exact Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity

/-- The fourth power sum controls every higher even power sum. This
keeps the sharp constant for paired roots. -/
theorem powerSum_le {c : ℕ → ℝ} (hc : c ∈ splitClosure) (h5 : powerSum c 4 = 0)
    (k : ℕ) : powerSum c (2*k+3) ≤ powerSum c 3 * (√(powerSum c 3 / 2))^k := by
  have h (δ : ℝ) (hδ : 0 < δ) :
      powerSum c (2*k+3) ≤ powerSum c 3 * (√(powerSum c 3 / 2 + δ^4))^k := by
    have hcl := (isClosed_le (continuous_const (y := δ^5)) (continuous_powerSum 4).abs).union
      (isClosed_le (continuous_powerSum (2*k+3)) ((continuous_powerSum 3).mul
        ((((continuous_powerSum 3).div_const 2).add (continuous_const (y := δ^4))).sqrt.pow k)))
    have hmem : δ^5 ≤ |powerSum c 4| ∨
        powerSum c (2*k+3) ≤ powerSum c 3 * (√(powerSum c 3 / 2 + δ^4))^k := by
      refine closure_minimal ?_ hcl hc
      rintro _ ⟨p,hs,h0,rfl⟩
      obtain ⟨d,r,hr⟩ := powerSum_of_splits hs h0
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, hr]
      exact or_iff_not_imp_left.mpr fun h' => bound_of_roots r hδ (lt_of_not_ge h') k
    exact hmem.resolve_left (by rw [h5, abs_zero]; exact not_le_of_gt (by positivity))
  have ht : Tendsto (fun δ : ℝ => powerSum c 3 * (√(powerSum c 3 / 2 + δ^4))^k)
      (𝓝[>] 0) (𝓝 (powerSum c 3 * (√(powerSum c 3 / 2))^k)) := by
    have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((((ht.pow 4).const_add (powerSum c 3 / 2)).sqrt.pow k).const_mul (powerSum c 3))
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
