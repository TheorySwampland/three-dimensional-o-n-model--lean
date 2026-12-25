module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Increase
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment

/-! The conditional means of positive matrices in the mixed norms with a Schatten
exponent at most two, positive/dominance.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {Ω n : Type} [Fintype Ω] [Fintype n] [DecidableEq n] {q r r' : ℝ}

theorem rpow_sub_le {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hq : 1 < q) :
    y ^ q - x ^ q ≤ q * (y ^ (q-1) * (y - x)) := by
  rcases (hx.trans hxy).eq_or_lt with h0 | h0
  · have h1 : x = 0 := by linarith
    rw [← h0, h1, sub_self, sub_self, mul_zero, mul_zero]
  · have h1 := one_add_mul_self_le_rpow_one_add (s := (x-y)/y)
      (by rw [le_div_iff₀ h0]; linarith) hq.le
    have h2 : 1 + (x-y)/y = x/y := by field_simp; ring
    rw [h2, Real.div_rpow hx h0.le, le_div_iff₀ (Real.rpow_pos_of_pos h0 q)] at h1
    have h3 : (1 + q*((x-y)/y)) * y^q = y^q - q * (y^(q-1) * (y-x)) := by
      rw [Real.rpow_sub_one h0.ne']; field_simp; ring
    linarith

theorem power_congr {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A = B)
    (θ : ℝ) : power hA θ = power hB θ := by subst h; rfl

/-- The increment of a power of the norm along an increasing step. -/
theorem norm_rpow_sub_le (hq : 1 < q) (h : r.HolderConjugate r') {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : Below A B) :
    norm r B ^ q - norm r A ^ q ≤
      q * trace (norm r B ^ (q-r) • power hB (r-1) * (B - A)) := by
  have h0 := norm_nonneg r A
  have h1 := norm_mono h.lt.le hA hAB
  refine (rpow_sub_le h0 h1 hq).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rcases (norm_nonneg r B).eq_or_lt with hN | hN
  · have h2 : norm r B - norm r A = 0 := by linarith
    have h3 : B = 0 := eq_zero_of_norm h.lt.le hN.symm
    have h4 : A = 0 := eq_zero_of_norm h.lt.le (by linarith)
    have h5 : B - A = 0 := by rw [h3, h4, sub_zero]
    rw [h2, h5, Matrix.mul_zero, trace_zero, mul_zero]
  have h2 : trace (power hB (r-1) * A) ≤ norm r B ^ (r-1) * norm r A := by
    have h3 := (le_abs_self _).trans (abs_trace_le h.symm (power hB (r-1)) A)
    rwa [posSemidef_transpose (power_posSemidef hB _), norm_power hB h.lt.le h.symm.lt.le
      h.sub_one_mul_conj] at h3
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_sub, trace_sub,
    trace_power_mul hB h.lt.le]
  have h3 : norm r B ^ (q-1) = norm r B ^ (q-r) * norm r B ^ (r-1) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have h4 : norm r B ^ r = norm r B ^ (r-1) * norm r B := by
    rw [← Real.rpow_add_one hN.ne', sub_add_cancel]
  rw [h3, h4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN.le _)
  rw [mul_sub]
  linarith

/-- The conditional means of a sequence of positive matrices, for every exponent
above one in the probability and a Schatten exponent in `(1,2]`. -/
theorem moment_cond_sum_le (hq : 1 < q) (h : r.HolderConjugate r') (hr : r ≤ 2) (T : Tree Ω)
    {X : ℕ → Ω → Matrix n n ℝ} (hX : ∀ s ω, (X s ω).PosSemidef) (S : ℕ) :
    T.moment q (fun ω => norm r (∑ s ∈ range S, T.cond s (X s) ω)) ≤
      q * growth q r * T.moment q fun ω => norm r (∑ s ∈ range S, X s ω) := by
  let Y : ℕ → Ω → Matrix n n ℝ := fun t ω => ∑ s ∈ range t, T.cond s (X s) ω
  have hE (s : ℕ) (ω : Ω) : (T.cond s (X s) ω).PosSemidef := Tree.cond_posSemidef (hX s) ω
  have hY (t : ℕ) (ω : Ω) : (Y t ω).PosSemidef := posSemidef_sum _ fun s _ => hE s ω
  have hstep (t : ℕ) (ω : Ω) : Y (t+1) ω - Y t ω = T.cond t (X t) ω := by
    simp only [Y, sum_range_succ, add_sub_cancel_left]
  have hi (ω : Ω) (t : ℕ) : Below (Y t ω) (Y (t+1) ω) := by rw [Below, hstep]; exact hE t ω
  have hK (t : ℕ) : T.Known t (Y (t+1)) := Tree.Known.sum _ fun s hs =>
    (T.known_cond s (X s)).mono (Nat.lt_succ_iff.mp (mem_range.mp hs))
  let Λ : ℕ → Ω → Matrix n n ℝ := fun t ω =>
    norm r (Y t ω) ^ (q-r) • power (hY t ω) (r-1)
  have hΛ (t : ℕ) : T.Known t (Λ (t+1)) := fun ω ω' hs => by
    have h1 := hK t ω ω' hs
    simp only [Λ]
    rw [power_congr (hY (t+1) ω) (hY (t+1) ω') h1, h1]
  let N : Ω → ℝ := fun ω => norm r (Y S ω)
  let Z : Ω → ℝ := fun ω => norm r (∑ s ∈ range S, X s ω)
  have hN (ω : Ω) : 0 ≤ N ω := norm_nonneg r _
  have h1 (ω : Ω) : N ω ^ q ≤ ∑ t ∈ range S, q * trace (Λ (t+1) ω * T.cond t (X t) ω) := by
    have h2 := sum_range_sub (fun t => norm r (Y t ω) ^ q) S
    have h3 : norm r (Y 0 ω) = 0 := by simp only [Y, range_zero, sum_empty, norm_zero h.lt]
    rw [h3, Real.zero_rpow (by linarith), sub_zero] at h2
    rw [show N ω ^ q = norm r (Y S ω) ^ q from rfl, ← h2]
    refine sum_le_sum fun t _ => ?_
    rw [← hstep]
    exact norm_rpow_sub_le hq h (hY t ω) (hY (t+1) ω) (hi ω t)
  have h2 (t : ℕ) : T.mean (fun ω => trace (Λ (t+1) ω * T.cond t (X t) ω)) =
      T.mean fun ω => trace (Λ (t+1) ω * X t ω) := by
    have h3 := T.mean_pairing ((LinearMap.mul ℝ (Matrix n n ℝ)).compr₂ (traceLinearMap n ℝ ℝ)) t
      (Λ (t+1)) (X t)
    rw [Tree.cond_of_known (hΛ t)] at h3
    exact h3.symm
  have h3 (ω : Ω) : ∑ t ∈ range S, trace (Λ (t+1) ω * X t ω) ≤
      growth q r * (N ω ^ (q-1) * Z ω) := by
    obtain ⟨Θ,hΘ,h4,h5⟩ := exists_increase hq h hr (fun t => hY t ω) (hi ω) S
    calc _ ≤ ∑ t ∈ range S, trace (Θ * X t ω) := sum_le_sum fun t ht =>
          (h5 (t+1) (mem_range.mp ht)).trace_mul_le (hX t ω)
      _ = trace (Θᵀ * ∑ t ∈ range S, X t ω) := by
          rw [Matrix.mul_sum, trace_sum, posSemidef_transpose hΘ]
      _ ≤ norm r' Θ * Z ω := (le_abs_self _).trans (abs_trace_le h.symm _ _)
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h4 (norm_nonneg r _)
  have hc := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 ≤ q := by linarith
  have h4 : T.moment q N ^ q ≤ q * growth q r * (T.moment q N ^ (q-1) * T.moment q Z) := by
    rw [T.moment_rpow hc.pos]
    simp only [abs_of_nonneg (hN _)]
    calc _ ≤ T.mean fun ω => ∑ t ∈ range S, q * trace (Λ (t+1) ω * T.cond t (X t) ω) :=
          Tree.mean_mono h1
      _ = q * T.mean fun ω => ∑ t ∈ range S, trace (Λ (t+1) ω * X t ω) := by
          rw [T.mean_sum, T.mean_sum, mul_sum]
          exact sum_congr rfl fun t _ => by rw [T.mean_mul, h2]
      _ ≤ q * T.mean fun ω => growth q r * (N ω ^ (q-1) * Z ω) :=
          mul_le_mul_of_nonneg_left (Tree.mean_mono h3) hq0
      _ = q * growth q r * T.mean fun ω => N ω ^ (q-1) * Z ω := by rw [T.mean_mul, mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq0 (growth_nonneg hq r))
          refine (T.mean_mul_le hc.symm (fun ω => N ω ^ (q-1)) Z).trans_eq ?_
          have h5 := T.moment_pow hc.symm.pos hc.sub_one_pos N
          simp only [abs_of_nonneg (hN _), hc.sub_one_mul_conj] at h5
          rw [h5]
  rcases (T.moment_nonneg q N).eq_or_lt with h0 | h0
  · change T.moment q N ≤ q * growth q r * T.moment q Z
    rw [← h0]
    exact mul_nonneg (mul_nonneg hq0 (growth_nonneg hq r)) (T.moment_nonneg q Z)
  · have h5 : T.moment q N ^ q = T.moment q N ^ (q-1) * T.moment q N := by
      rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
    rw [h5, mul_left_comm] at h4
    exact le_of_mul_le_mul_left h4 (Real.rpow_pos_of_pos h0 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
