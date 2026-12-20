module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeOrder
public import NonzeroQFT.InsertionSpectrumTail

/-! Real-point spectral cutoff error with a uniform logarithmic threshold.
The scalar moment identity and the complement projection estimate come from
the fixed insertion spectral calculus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open NonzeroQFT MeasureTheory Hilbert6.Spectral.Unbounded

theorem time_markov {B R : ℝ} (k : ℕ) (hB : 0 < B) (hR : 0 ≤ R)
    (hq : 16384 * Real.log (Real.exp 1 + k) ≤ R^2/B) :
    ∃ n : ℕ, 0 < R ∧
      (B * Real.log (Real.exp 1 + ((n+1:ℕ):ℝ) + k))^(n+1+k) / R^(2*n) ≤
        (Real.sqrt B ^ (k+1) *
          Real.exp (-(Real.log 2/2) * Real.exp (R^2 / (16*B))))^2 := by
  let q := R^2/B
  have hq₀ : 0 < q := by unfold q; linarith [log_length_ge k]
  have hRp : 0 < R := hR.lt_of_ne (by
    intro he
    unfold q at hq₀
    rw [← he] at hq₀
    simp at hq₀)
  obtain ⟨n,hn,hL,hpow⟩ := time_order k hq
  refine ⟨n,hRp,?_⟩
  let L := Real.log (Real.exp 1 + ((n+1:ℕ):ℝ) + k)
  have hL₀ : 0 ≤ L := Real.log_nonneg (by
    linarith [Real.add_one_le_exp 1,Nat.cast_nonneg (α := ℝ) (n+1),Nat.cast_nonneg (α := ℝ) k])
  have hratio : B * L / R^2 ≤ 1/8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hRp)).mpr
    apply (mul_le_mul_of_nonneg_left hL hB.le).trans_eq
    field_simp
  have hexp : (1/2 : ℝ)^n ≤ Real.exp (-(Real.log 2/2) * Real.exp (R^2/(16*B))) := by
    rw [show (1/2 : ℝ)^n = Real.exp (-(n:ℝ) * Real.log 2) by
      rw [neg_mul,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by norm_num)]
      simp]
    apply Real.exp_le_exp.mpr
    rw [show R^2/(16*B) = R^2/B/16 by rw [div_div,mul_comm B]]
    nlinarith [mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  calc
    _ = B^(k+1) * (L^(k+1) * (B*L/R^2)^n) := by
      change (B*L)^(n+1+k)/R^(2*n) = _
      rw [show n+1+k = k+1+n by omega,pow_add,mul_pow,pow_mul,div_pow]
      ring
    _ ≤ B^(k+1) * ((2:ℝ)^n * (1/8)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hratio n)
        (by positivity) (by positivity)
    _ = (Real.sqrt B ^ (k+1) * (1/2 : ℝ)^n)^2 := by
      rw [← mul_pow,mul_pow _ _ 2,← pow_mul,mul_comm (k+1),pow_mul,Real.sq_sqrt hB.le,
        ← pow_mul,mul_comm n 2,pow_mul]
      norm_num
    _ ≤ _ := by gcongr

theorem time_cutoff_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : ℕ → H) (hv : ∀ n, (v n,v (n+1)) ∈ A.graph) {B R : ℝ}
    (k : ℕ) (hB : 0 < B) (hR : 0 ≤ R)
    (hq : 16384 * Real.log (Real.exp 1 + k) ≤ R^2/B)
    (hg : ∀ n : ℕ, ‖v n‖^2 ≤ (B * Real.log (Real.exp 1 + (n:ℝ) + k))^(n+k)) :
    ‖insertionSpectralCutoff hA R (v 0) - v 1‖ ≤
      Real.sqrt B ^ (k+1) * Real.exp (-(Real.log 2/2) * Real.exp (R^2 / (16*B))) := by
  choose w hw hw' using fun n => A.mem_graph_iff.mp (hv n)
  dsimp only at hw hw'
  have hstep (n : ℕ) : A (w n) = (w (n+1) : H) := (hw' n).trans (hw _).symm
  obtain ⟨n,hRp,hbound⟩ := time_markov k hB hR hq
  obtain ⟨hi,he⟩ := insertionSpectrum_moment_eq hA w hstep (n+1)
  rw [norm_sub_rev,← hw 0,← hw' 0]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_insertionSpectralCutoff_sq hA hR]
  apply (insertionTail_markov _ hRp n hi).trans
  rw [he,hw (n+1)]
  exact (div_le_div_of_nonneg_right (hg (n+1)) (by positivity)).trans hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
