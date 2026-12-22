module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeTail

/-! Use the critical moment order with a squared logarithmic cutoff. This keeps the same double exponential tail when second harmonic slots are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open NonzeroQFT MeasureTheory Hilbert6.Spectral.Unbounded
open Critical.Rotation (time_order log_length_ge)
open Real (log exp)

theorem order (k : ℕ) {B q : ℝ} (hB : 0 < B) (hq : 16384 * log (exp 1 + k) ≤ q) :
    ∃ n : ℕ,
      (B * log (exp 1 + ((n+1:ℕ):ℝ) + k)^2)^(n+1+k) / (B*q^2)^n ≤
        B^(k+1) * exp (-(log 2/2) * exp (q/16)) := by
  have hq₀ : 0 < q := by linarith [log_length_ge k]
  obtain ⟨n,hn,hL,hpow⟩ := time_order k hq
  let L := log (exp 1 + ((n+1:ℕ):ℝ) + k)
  have hL₀ : 0 ≤ L := Real.log_nonneg (by
    linarith [Real.add_one_le_exp 1,Nat.cast_nonneg (α := ℝ) (n+1),Nat.cast_nonneg (α := ℝ) k])
  have hl : L / q ≤ 1/8 := by rw [div_le_iff₀ hq₀]; unfold L; linarith
  have hh : (1/2 : ℝ)^n ≤ exp (-(log 2/2) * exp (q/16)) := by
    rw [show (1/2 : ℝ)^n = exp (-(n:ℝ) * log 2) by
      rw [neg_mul,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by norm_num)]
      simp]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  refine ⟨n,?_⟩
  calc
    _ = B^(k+1) * ((L^(k+1))^2 * ((L/q)^2)^n) := by
      change (B * L^2)^(n+1+k) / (B*q^2)^n = _
      rw [show n+1+k = k+1+n by omega,pow_add,mul_pow,mul_pow,mul_pow,div_pow,div_pow,
        ← pow_mul L 2 (k+1),Nat.mul_comm 2 (k+1),pow_mul]
      field_simp
    _ ≤ B^(k+1) * (((2:ℝ)^n)^2 * ((1/8:ℝ)^2)^n) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ (by positivity) hpow 2)
        (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hl 2) n)
        (by positivity) (by positivity)) (by positivity)
    _ ≤ B^(k+1) * exp (-(log 2/2) * exp (q/16)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul,Nat.mul_comm n,pow_mul,← mul_pow]
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)^2 * (1/8)^2 ≤ 1/2) n).trans hh

theorem tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : ℕ → H) (hv : ∀ n, (v n,v (n+1)) ∈ A.graph) {B q : ℝ}
    (k : ℕ) (hB : 0 < B)
    (hq : 16384 * Real.log (Real.exp 1 + k) ≤ q)
    (hg : ∀ n : ℕ, ‖v n‖ ≤ (B * Real.log (Real.exp 1 + (n:ℝ) + k)^2)^(n+k)) :
    ‖insertionSpectralCutoff hA (B*q^2) (v 0) - v 1‖ ≤
      B ^ (k+1) * Real.exp (-(Real.log 2/2) * Real.exp (q / 16)) := by
  choose w hw hw' using fun n => A.mem_graph_iff.mp (hv n)
  dsimp only at hw hw'
  have hstep (n : ℕ) : A (w n) = (w (n+1) : H) := (hw' n).trans (hw _).symm
  obtain ⟨n,hbound⟩ := order k hB hq
  have hq₀ : 0 < q := by linarith [log_length_ge k]
  have hRp : 0 < B*q^2 := by positivity
  obtain ⟨hi,he⟩ := insertionSpectrum_moment_eq hA w hstep (n+1)
  rw [norm_sub_rev,← hw 0,← hw' 0]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_insertionSpectralCutoff_sq hA hRp.le]
  apply (insertionTail_markov _ hRp n hi).trans
  rw [he,hw (n+1)]
  rw [Nat.mul_comm 2 n,pow_mul,← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right (hg (n+1)) (by positivity)).trans hbound) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
