module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Compress
import Mathlib.Algebra.Order.Star.Real

/-! The conditional means of positive matrices in the Schatten norms with an exponent
between three and six, slow/cap.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {p q : ℝ}

theorem Tree.moment_mul_sq_le {Ω : Type} [Fintype Ω] (T : Tree Ω) (hp : 0 < p) {X Y : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω) :
    T.moment (p/3) (fun ω => X ω * Y ω ^ 2) ≤ T.moment p X * T.moment p Y ^ 2 := by
  have hp3 : 0 < p/3 := by linarith
  have h3 : (3:ℝ).HolderConjugate (3/2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hX0 := T.moment_nonneg p X
  have hY0 := T.moment_nonneg p Y
  rw [T.moment_le_iff hp3 (mul_nonneg hX0 (sq_nonneg _))]
  have h1 := T.moment_pow (p := 3) (q := p/3) (by norm_num) hp3 X
  have h2 := T.moment_pow (p := 3/2) (q := 2*(p/3)) (by norm_num) (by linarith) Y
  rw [show p/3*3 = p by ring] at h1
  rw [show 2*(p/3)*(3/2) = p by ring] at h2
  simp only [abs_of_nonneg (hX _)] at h1
  simp only [abs_of_nonneg (hY _)] at h2
  have h4 (y : ℝ) (hy : 0 ≤ y) : (y ^ 2) ^ (p/3) = y ^ (2*(p/3)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, Nat.cast_ofNat]
  refine le_trans (le_of_eq ?_) ((T.mean_mul_le h3 (fun ω => X ω ^ (p/3))
    fun ω => Y ω ^ (2*(p/3))).trans_eq ?_)
  · congr 1
    funext ω
    rw [abs_of_nonneg (mul_nonneg (hX ω) (sq_nonneg _)), Real.mul_rpow (hX ω) (sq_nonneg _),
      h4 _ (hY ω)]
  · rw [h1, h2, Real.mul_rpow hX0 (sq_nonneg _), h4 _ hY0]

/-- The sum of the conditional means of positive matrices is controlled by their sum. -/
theorem compensator (hq : 3 < q) (hq' : q ≤ 6) (hp : 3 < p) : ∃ K, 0 ≤ K ∧ ∀ {Ω n : Type}
    [Fintype Ω] [Fintype n] [DecidableEq n] (T : Tree Ω) {X : ℕ → Ω → Matrix n n ℝ}
    (_ : ∀ s ω, (X s ω).PosSemidef) (S : ℕ),
      T.mixed p q (fun ω => ∑ s ∈ range S, T.cond s (X s) ω) ≤
        K * T.mixed p q fun ω => ∑ s ∈ range S, X s ω := by
  obtain ⟨κ,hκ⟩ := exists_triangular_of_two_le (p := q) (by linarith)
  have hc := Real.HolderConjugate.conjExponent (show 1 < q/3 by linarith)
  let L : ℝ := p/3 * growth (p/3) (q/3)
  have hL : 0 ≤ L := mul_nonneg (by linarith) (growth_nonneg (by linarith) _)
  refine ⟨4*L*κ^2, by positivity, fun {Ω n} _ _ _ T {X} hX S => ?_⟩
  have hp3 : 0 < p/3 := by linarith
  have hE (s : ℕ) (ω : Ω) : (T.cond s (X s) ω).PosSemidef := Tree.cond_posSemidef (hX s) ω
  let Y : ℕ → Ω → Matrix n n ℝ := fun t ω => ∑ s ∈ range (t+1), T.cond s (X s) ω
  have hY (t : ℕ) (ω : Ω) : (Y t ω).PosSemidef := posSemidef_sum _ fun s _ => hE s ω
  have hYk (t : ℕ) : T.Known t (Y t) := Tree.Known.sum _ fun s hs =>
    (T.known_cond s (X s)).mono (Nat.lt_succ_iff.mp (mem_range.mp hs))
  let Z : ℕ → Ω → Matrix n n ℝ := fun t ω => Y t ω * X t ω * Y t ω
  have hZ (t : ℕ) (ω : Ω) : (Z t ω).PosSemidef := by
    have h1 := (below_zero (hX t ω)).conj (Y t ω)
    rwa [posSemidef_transpose (hY t ω), Matrix.mul_zero, Matrix.zero_mul, Below, sub_zero] at h1
  have hZc (t : ℕ) (ω : Ω) : T.cond t (Z t) ω = Y t ω * T.cond t (X t) ω * Y t ω :=
    Tree.cond_known_map (hYk t) (fun A : Matrix n n ℝ =>
      (LinearMap.mulRight ℝ A).comp (LinearMap.mulLeft ℝ A)) (X t) ω
  let N : Ω → ℝ := fun ω => norm q (∑ s ∈ range S, T.cond s (X s) ω)
  let ζ : Ω → ℝ := fun ω => norm q (∑ s ∈ range S, X s ω)
  have hN (ω : Ω) : 0 ≤ N ω := norm_nonneg q _
  have hζ (ω : Ω) : 0 ≤ ζ ω := norm_nonneg q _
  have h1 (ω : Ω) : N ω ^ 3 ≤ 4 * norm (q/3) (∑ t ∈ range S, T.cond t (Z t) ω) := by
    simp only [hZc]
    exact norm_cube_le hq.le (fun s => hE s ω) S
  have h2 (ω : Ω) : norm (q/3) (∑ t ∈ range S, Z t ω) ≤ κ^2 * (ζ ω * N ω ^ 2) :=
    norm_compress_le hq.le hκ (fun s => hE s ω) (fun s => hX s ω) S
  have h3 := moment_cond_sum_le (q := p/3) (by linarith) hc (by linarith) T hZ S
  have h4 : T.moment p N ^ 3 = T.moment (p/3) fun ω => N ω ^ 3 := by
    have h5 := T.moment_pow (p := p/3) (q := 3) hp3 (by norm_num) N
    simp only [abs_of_nonneg (hN _), show 3*(p/3) = p by ring, Real.rpow_ofNat] at h5
    exact h5.symm
  have hm := T.moment_nonneg p N
  have h5 : T.moment p N ^ 3 ≤ 4*L*κ^2 * T.moment p ζ * T.moment p N ^ 2 := by
    rw [h4]
    calc _ ≤ T.moment (p/3) fun ω => 4 * norm (q/3) (∑ t ∈ range S, T.cond t (Z t) ω) :=
          Tree.moment_mono hp3.le fun ω => by
            rw [abs_of_nonneg (pow_nonneg (hN ω) 3)]
            exact (h1 ω).trans (le_abs_self _)
      _ = 4 * T.moment (p/3) fun ω => norm (q/3) (∑ t ∈ range S, T.cond t (Z t) ω) := by
          rw [T.moment_smul hp3, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      _ ≤ 4 * (L * T.moment (p/3) fun ω => norm (q/3) (∑ t ∈ range S, Z t ω)) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 4 * (L * T.moment (p/3) fun ω => κ^2 * (ζ ω * N ω ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Tree.moment_mono hp3.le fun ω => ?_) hL) (by norm_num)
          rw [abs_of_nonneg (norm_nonneg _ _)]
          exact (h2 ω).trans (le_abs_self _)
      _ ≤ 4 * (L * (κ^2 * (T.moment p ζ * T.moment p N ^ 2))) := by
          rw [T.moment_smul hp3, abs_of_nonneg (sq_nonneg κ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (T.moment_mul_sq_le (by linarith) hζ hN) (sq_nonneg κ)) hL) (by norm_num)
      _ = _ := by ring
  change T.moment p N ≤ 4*L*κ^2 * T.moment p ζ
  rcases hm.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (by positivity) (T.moment_nonneg p ζ)
  · refine le_of_mul_le_mul_right ?_ (pow_pos h0 2)
    rwa [← pow_succ']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
