module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Value

/-! Uniform point evaluation in the counting norm, slow/exchange.md. We sum the
squared interpolation inequality over all spacings. At a fixed node index no
two spacing triples give the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset

variable {o x : Site} {d k : ℕ} {f : Site → ℝ}

/-- A bound independent of the cell side and origin. -/
def cost (k : ℕ) : ℝ := (8*(k:ℝ)^2)^3 * (k^3 * 64 * k^3)

theorem Fits.grid_le (hf : Fits o d k x f) {q : Triple} (hq : q ∈ cube (width d k)) :
    f x ^ 2 ≤ ((k:ℝ)^3 * 64) * ∑ i ∈ cube k, f (sample o d x q i) ^ 2 := by
  rw [← hf q hq]
  refine (sum_mul_sq_le_sq_mul_sq (cube k) (coeff k) (fun i => f (sample o d x q i))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_le_card_nsmul _ _ 64 fun i hi => coeff_sq_le hi).trans_eq ?_
  rw [card_cube, nsmul_eq_mul, Nat.cast_pow]

theorem sample_sum_le (o : Site) (hd : 1 ≤ d) (x : Site) (f : Site → ℝ) {i : Triple}
    (hi : i ∈ cube k) :
    ∑ q ∈ cube (width d k), f (sample o d x q i) ^ 2 ≤ ∑ y ∈ cell o d x, f y ^ 2 := by
  let A := (cube (width d k)).image fun q => sample o d x q i
  have hA : A ⊆ cell o d x := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact sample_mem o hd x hq hi
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun y => f y ^ 2)
    hA fun _ _ _ => sq_nonneg _)
  unfold A
  rw [sum_image (sample_injective o d x i).injOn]

theorem Fits.sum_le (hf : Fits o d k x f) (hd : 1 ≤ d) :
    (width d k:ℝ)^3 * f x ^ 2 ≤ ((k:ℝ)^3 * 64 * k^3) * ∑ y ∈ cell o d x, f y ^ 2 := by
  have h := sum_le_sum (s := cube (width d k)) fun q hq => hf.grid_le hq
  rw [sum_const, card_cube, nsmul_eq_mul, Nat.cast_pow, ← mul_sum, sum_comm] at h
  refine h.trans ?_
  rw [mul_assoc ((k:ℝ)^3 * 64)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_card_nsmul _ _ _ fun i hi => sample_sum_le o hd x f hi).trans_eq ?_
  rw [card_cube, nsmul_eq_mul, Nat.cast_pow]

theorem Fits.bound (hf : Fits o d k x f) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    f x ^ 2 ≤ cost k / (d:ℝ)^3 * ∑ y ∈ cell o d x, f y ^ 2 := by
  have h : (d:ℝ) ≤ 8*k^2 * width d k := by
    unfold width
    exact_mod_cast (Nat.lt_mul_div_succ d (show 0 < 8*k^2 by positivity)).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (f x ^ 2)]
  calc _ ≤ (8*(k:ℝ)^2 * width d k)^3 * f x^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3) (sq_nonneg _)
    _ = (8*(k:ℝ)^2)^3 * ((width d k:ℝ)^3 * f x^2) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by rw [cost, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.sum_le hd) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
