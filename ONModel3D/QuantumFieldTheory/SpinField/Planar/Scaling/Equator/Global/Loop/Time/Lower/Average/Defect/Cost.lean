module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Definition

/-! Combine the two transfer bounds and the four-defect partition estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open UniqueCFT.Entropy

private theorem normalized_cost {A I B Z Z₄ k m p q ε w : ℝ} {T : ℕ}
    (hk : 0 < k)
    (hjoin : A^2 ≤ I*B)
    (hout : (B/k^(2*T))^4 ≤ Z₄/Real.exp (q-ε))
    (hin : I^2 ≤ Z^2*Real.exp (p/2-600*m))
    (hclose : (Z^4*Z₄)*Real.exp p ≤ Real.exp (q+w))
    (hw : w+ε ≤ 1192*m) :
    A ≤ k^T*Real.exp (-m) := by
  let S := k^T
  have hS : 0 < S := pow_pos hk _
  have hE : (B/S^2)^4 ≤ Z₄/Real.exp (q-ε) := by
    simpa only [S, ← pow_mul, Nat.mul_comm T 2] using hout
  suffices h : A/S ≤ Real.exp (-m) by
    simpa only [mul_comm] using (div_le_iff₀ hS).mp h
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (Real.exp_pos _).le
  calc
    (A/S)^8 = (A^2/S^2)^4 := by rw [← div_pow, ← pow_mul]
    _ ≤ (I*B/S^2)^4 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hjoin (sq_nonneg _)) _
    _ = (I^2)^2*(B/S^2)^4 := by
      rw [mul_div_assoc,mul_pow]
      congr 1
      ring
    _ ≤ (Z^2*Real.exp (p/2-600*m))^2*(Z₄/Real.exp (q-ε)) :=
      mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hin _) hE (by positivity) (by positivity)
    _ = ((Z^4*Z₄)*Real.exp p) * Real.exp (-1200*m-q+ε) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul, div_eq_mul_inv Z₄, ← Real.exp_neg]
      rw [mul_mul_mul_comm (Z^(2*2)) _ Z₄ _, ← Real.exp_add]
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ Real.exp (q+w)*Real.exp (-1200*m-q+ε) :=
      mul_le_mul_of_nonneg_right hclose (Real.exp_pos _).le
    _ = Real.exp (w+ε-1200*m) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-m)^8 := by
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hw]

/-- The normalized finite trial has a full exponential cancellation budget. -/
theorem cost {g : Layout} {J s₀ C M m : ℕ} {K : ℕ → ℝ} {r : ℝ}
    {B₀ E₀ : Finset Sweep.Site} (fit : g.Fits J K s₀ C M r m B₀ E₀)
    {A I B Z Z₄ k P ε K' : ℝ} (hk : 0 < k)
    (hε : ε ≤ 1/((C:ℝ)+1)) (hK' : K' ≤ K g.q₁)
    (hjoin : A^2 ≤ I*B)
    (hout : (B/k^(2*(4*g.L)))^4 ≤
      Z₄/Real.exp (8*(4*(g.L:ℝ))*((g.s.val:ℝ)^2*P-ε)))
    (hin : I^2 ≤ Z^2 * Real.exp
      (((g.h:ℝ)+1)*((g.T.val:ℝ)*(2*(g.d.val:ℝ)*P))-600*m))
    (hclose : (Z^4*Z₄)*Real.exp (8*(g.d.val:ℝ)*((g.h:ℝ)+1)*(4*(g.L:ℝ))*P) ≤
      Real.exp (8*(g.s.val:ℝ)^2*(4*(g.L:ℝ))*P + K g.q₁*g.b₀.val + K'*g.gap+ε*g.R.val)) :
    A ≤ k^(4*g.L)*Real.exp (-(m:ℝ)) := by
  have hT : (g.T.val:ℝ) = 8*(g.L:ℝ) := by exact_mod_cast fit.period
  have hTm : (g.T.val:ℝ) ≤ (C:ℝ)*m := by exact_mod_cast fit.period_order
  have hε₁ : ε ≤ 1 := hε.trans ((div_le_iff₀ (by positivity : 0 < (C:ℝ)+1)).mpr
    (by linarith only [Nat.cast_nonneg (α := ℝ) C]))
  have hεm : ε*(g.T.val:ℝ) ≤ m := by
    have h₁ := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) g.T.val)
    have h₂ : (g.T.val:ℝ)/((C:ℝ)+1) ≤ m := by
      rw [div_le_iff₀ (by positivity : 0 < (C:ℝ)+1)]
      linarith only [hTm,Nat.cast_nonneg (α := ℝ) m]
    rw [one_div_mul_eq_div] at h₁
    exact h₁.trans h₂
  have htax : K g.q₁*(g.b₀.val:ℝ)+K'*g.gap+ε*g.R.val ≤ m := by
    have h₁ := mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg (α := ℝ) g.gap)
    have h₂ := mul_le_mul_of_nonneg_right hε₁ (Nat.cast_nonneg (α := ℝ) g.R.val)
    linarith only [fit.spend,h₁,h₂]
  let p := 8*(g.d.val:ℝ)*((g.h:ℝ)+1)*(4*(g.L:ℝ))*P
  let q := 8*(g.s.val:ℝ)^2*(4*(g.L:ℝ))*P
  let tax := K g.q₁*(g.b₀.val:ℝ)+K'*g.gap+ε*g.R.val
  let loss := 8*(4*(g.L:ℝ))*ε
  refine normalized_cost (Z := Z) (Z₄ := Z₄) (p := p) (q := q) (w := tax) (ε := loss)
    hk hjoin ?_ ?_ ?_ ?_
  · have heq : q-loss = 8*(4*(g.L:ℝ))*((g.s.val:ℝ)^2*P-ε) := by
      dsimp [q,loss]
      ring
    rwa [heq]
  · have heq : p/2 = ((g.h:ℝ)+1)*((g.T.val:ℝ)*(2*(g.d.val:ℝ)*P)) := by
      dsimp [p]
      rw [hT]
      ring
    rwa [heq]
  · simpa only [q,p,tax,add_assoc] using hclose
  · dsimp only [loss]
    have h : tax ≤ m := htax
    have hloss : 8*(4*(g.L:ℝ))*ε ≤ 4*m := by
      rw [hT] at hεm
      linarith only [hεm]
    linarith only [h,hloss,Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
