module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison

/-! External legs left after the first ordinary chain is disclosed. Each
label contributes its remaining radius even if an opposite label is at
the same site. This is the residual vacuum convention of
`large-charge/rejoining.md`, (4), and `non-gaussianity/branch/erasure.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

/-- Multi-leg response with the current partition function divided out. -/
def residual (q : I → ℝ) (p n : I → ℕ) : ℝ := tagged g q p n / vacuum g q

theorem residual_eq (q : I → ℝ) (p n : I → ℕ) :
    residual g q p n = ratePower (Real.sqrt ∘ q) p * ratePower (Real.sqrt ∘ q) n *
      fourier g.charge (g.weaken q) (monomial evaluation p / monomial evaluation n) := by
  rw [residual,tagged,vacuum,fourier,mul_div_assoc]

theorem tagged_eq (q : I → ℝ) (p n : I → ℕ) :
    tagged g q p n = vacuum g q * residual g q p n := by
  rw [residual,mul_div_cancel₀ _ (vacuum_pos _ _).ne']

theorem continuous_tagged (p n : I → ℕ) : Continuous fun q => tagged g q p n := by
  have hc (k : I → ℕ) : Continuous fun q : I → ℝ => ratePower (Real.sqrt ∘ q) k :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).sqrt.pow _
  exact ((hc p).mul (hc n)).mul (continuous_coefficient g _)

theorem continuous_residual (p n : I → ℕ) : Continuous fun q => residual g q p n :=
  (continuous_tagged g p n).div (continuous_vacuum g) fun q => (vacuum_pos g q).ne'

theorem residual_nonneg (q : I → ℝ) (p n : I → ℕ) : 0 ≤ residual g q p n :=
  div_nonneg (tagged_nonneg _ _ _ _) (vacuum_pos _ _).le

theorem residual_mono {q r : I → ℝ} (h : q ≤ r) (p n : I → ℕ) :
    residual g q p n ≤ residual g r p n := by
  have h₀ (v : I → ℝ) (k : I → ℕ) : 0 ≤ ratePower (Real.sqrt ∘ v) k :=
    ratePower_nonneg (fun i => Real.sqrt_nonneg (v i)) k
  have hw (k : I → ℕ) : ratePower (Real.sqrt ∘ q) k ≤ ratePower (Real.sqrt ∘ r) k :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Real.sqrt_nonneg _) _)
      (fun i _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (h i)) _)
  rw [residual_eq,residual_eq]
  refine mul_le_mul (mul_le_mul (hw p) (hw n) (h₀ _ _) (h₀ _ _)) ?_
    (fourier_nonneg _ (g.weaken_nonneg q) _) (mul_nonneg (h₀ _ _) (h₀ _ _))
  rw [fourier_eq,fourier_eq]
  exact comparison _ (g.weaken_nonneg q) (g.weaken_mono h) _ _ _

theorem tagged_mono {q r : I → ℝ} (h : q ≤ r) (p n : I → ℕ) :
    tagged g q p n ≤ tagged g r p n := by
  rw [tagged_eq,tagged_eq]
  exact mul_le_mul (vacuum_mono g h) (residual_mono g h p n)
    (residual_nonneg _ _ _ _) (vacuum_pos _ _).le

theorem residual_one (p n : I → ℕ) :
    residual g 1 p n = fourier g.charge g.coupling
      (monomial evaluation p / monomial evaluation n) := by
  simp [residual_eq,ratePower]

theorem residual_le_one {q : I → ℝ} (h : q ≤ 1) (p n : I → ℕ) :
    residual g q p n ≤ 1 := by
  refine (residual_mono g h p n).trans ?_
  rw [residual_one]
  exact fourier_le_one _ _ _

theorem residual_zero (q : I → ℝ) : residual g q 0 0 = 1 := by
  rw [residual,tagged_zero,div_self (vacuum_pos g q).ne']

theorem residual_comm (q : I → ℝ) (p n : I → ℕ) :
    residual g q p n = residual g q n p := by
  rw [residual_eq,residual_eq,mul_comm (ratePower _ p),← fourier_inv,inv_div]

variable [DecidableEq I]

theorem residual_single (q : I → ℝ) (a b : I) :
    residual g q (Pi.single a 1) (Pi.single b 1) = response g q a b := by
  rw [residual,tagged_single,response_eq]

theorem residual_pair {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    residual g q (Pi.single b 1 + Pi.single a 1) (Pi.single x 1 + Pi.single x 1) =
      pairResponse g q a b x := by
  rw [residual,tagged_pair g hq,pairResponse]

/-- All possible terminal labels at a site have the same residual reading. -/
def terminal (q : I → ℝ) (p n : I → ℕ) (a : I) : ℝ :=
  (n a : ℝ) * residual g q p (n - Pi.single a 1)

theorem continuous_terminal (p n : I → ℕ) (a : I) :
    Continuous fun q => terminal g q p n a :=
  continuous_const.mul (continuous_residual _ _ _)

theorem terminal_nonneg (q : I → ℝ) (p n : I → ℕ) (a : I) :
    0 ≤ terminal g q p n a :=
  mul_nonneg (Nat.cast_nonneg _) (residual_nonneg _ _ _ _)

theorem terminal_mono {q r : I → ℝ} (h : q ≤ r) (p n : I → ℕ) (a : I) :
    terminal g q p n a ≤ terminal g r p n a :=
  mul_le_mul_of_nonneg_left (residual_mono _ h _ _) (Nat.cast_nonneg _)

/-- The terminal cost includes the vacuum once. The response for the
other labels is read on the graph left by this last stay. -/
theorem tagged_terminal_step (q : I → ℝ) (hq : 0 ≤ q) (p n : I → ℕ) (a : I) :
    tagged g q (p + Pi.single a 1) n =
      (∫ t in (0 : ℝ)..q a, vacuum g (Function.update q a t) *
        terminal g (Function.update q a t) p n a) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a,
        tagged g (Function.update q a t) (p + Pi.single j 1) n := by
  rw [tagged_step g q hq]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [terminal,tagged_eq,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
