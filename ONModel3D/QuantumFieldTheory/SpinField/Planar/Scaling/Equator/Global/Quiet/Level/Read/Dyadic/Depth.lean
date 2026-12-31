module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reducing tip clearance by a factor b adds at most a logarithmic
number of dyadic levels. The threshold then grows at most linearly
in the logarithm and the final price grows at most cubically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic

open Real Price

variable {A b d s E ε C D : ℝ}

private theorem depth (hb : 0 < b) :
    ∃ n : ℕ, 1 ≤ (2:ℝ)^n*b ∧ (n:ℝ) ≤ (1/log 2+1)*(1+|log b|) := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  let n := ⌈|log b|/log 2⌉₊
  refine ⟨n,?_,?_⟩
  · rw [← log_le_log_iff one_pos (by positivity),log_one,log_mul (by positivity) hb.ne',
      log_pow]
    have he : |log b| ≤ n*log 2 := (div_le_iff₀ ht).mp (Nat.le_ceil _)
    linarith only [he,neg_le_abs (log b)]
  have hn : (n:ℝ) < |log b|/log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [show |log b|/log 2 = 1/log 2 * |log b| by ring] at hn
  linarith only [hn,one_div_pos.mpr ht,abs_nonneg (log b)]

theorem mesh (hE : 0 < E) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ b : ℝ, 0 < b → ∀ s : ℝ, 1 ≤ s → ∀ d : ℝ, 0 < d →
      Nonempty (Mesh b d E ε s (A*(1+|log b|))) := by
  obtain ⟨A,hA,hp⟩ := parameters one_pos hE he
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  let B := E*(1/log 2+1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A+B,hA.trans (le_add_of_nonneg_right hB.le),?_⟩
  intro b hb s hs d hd
  obtain ⟨n,hn,hn'⟩ := depth hb
  obtain ⟨f⟩ := hp s hs (b*d) (mul_pos hb hd)
  refine ⟨⟨f.t,n+f.l,f.pos,by simpa only [one_mul] using f.fine,
    by simpa only [one_mul] using f.room,by simpa only [one_mul] using f.radical,?_,?_⟩⟩
  · rw [pow_add,mul_assoc]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left f.high (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hn hd.le]
  let L := 1+|log b|
  have hl : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hx : E*n ≤ B*L := by
    rw [show B*L = E*((1/log 2+1)*(1+|log b|)) by unfold B L; ring]
    exact mul_le_mul_of_nonneg_left hn' hE.le
  have hy := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hs (n := 8))
  have hz : A*s^8 + B*L ≤ (A+B)*L*s^8 := by
    have ha := mul_le_mul_of_nonneg_left hl (zero_le_one.trans hy)
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n := 8))
      (mul_nonneg hB.le (zero_le_one.trans hl))
    linarith only [ha,hh]
  have hw := mul_nonneg (sub_nonneg.mpr hy) (mul_nonneg hB.le (zero_le_one.trans hl))
  have hw' := mul_nonneg hB.le (zero_le_one.trans hl)
  refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg (zero_le_one.trans hy) hw') hz 2)
  rw [Nat.cast_add]
  linarith only [f.test,hx,hw,hw',sq_nonneg (B*L)]

theorem cost_le (k : ℕ) (hC : 0 < C) (hD : 0 < D) (A b : ℝ) :
    cost k (A*(1+|log b|)) C D ≤ cost k A C D * (1+|log b|)^3 := by
  have ht : 1 ≤ (1+|log b|)^3 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hp := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 + 36*C + (k:ℝ)*D)
  unfold cost
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic
end
