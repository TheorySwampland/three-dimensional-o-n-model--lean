module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict.Moment

/-! A strictly negative real fourth cumulant forces a positive magnetic
defect for the common increment. The two other windows preserve the
strict inequality, ruling out the Gaussian identity for the first two
coefficients without any full-mesh limit assumption. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision NonGaussian MeasureTheory

variable {μ : FieldLaw 2} {A : Source} {f : RealTest}

theorem RegularLaw.defect_strict (hm : RegularLaw μ)
    (hk : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ u : Fin 4 → RealTest, IsQuartet u →
      fourthCumulant μ e u < 0) (hf : Window f) (hne : f ≠ 0) : 0 < defect μ f f f f := by
  have he : ‖(EuclideanSpace.single (0 : Fin 2) 1 : SpinSpace 2)‖ = 1 :=
    (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  have hc := hk _ he (fun _ => f) (fun _ => ⟨hne,hf.2⟩)
  let m (n : ℕ) := ∫ ω : Field 2, ω (componentTest 0 f)^n ∂μ.toMeasure
  simp only [fourthCumulant, wickSum, Fin.prod_const, ← sq] at hc
  change m 4 - (m 2 ^ 2 + m 2 ^ 2 + m 2 ^ 2) < 0 at hc
  have h₂ := hm.even_moment hf 1
  have h₄ := hm.even_moment hf 2
  norm_num [Nat.choose, List.replicate_succ] at h₂ h₄
  have hpair : (moment μ [f] [f]).re = 2 * m 2 := by
    unfold m
    linarith only [h₂]
  rw [defect, hpair]
  unfold m at hc ⊢
  linarith only [hc, h₄]

private theorem defect_zero (hm : RegularLaw μ) (ha : Valid A)
    (he : 2 * coefficient μ A 2 = coefficient μ A 1 ^ 2) :
    defect μ (A 0) (A 0) (A 1) (A 1) = 0 := by
  have hr : moment μ [A 0] [A 1] = ((moment μ [A 0] [A 1]).re : ℂ) :=
    hm.stable.symmetric.real [⟨A 0, ha 0⟩] [⟨A 1, ha 1⟩]
  have hw : moment μ [A 0,A 0] [A 1,A 1] = 2 * moment μ [A 0] [A 1] ^ 2 := by
    calc
      _ = 2 * (2 * coefficient μ A 2) := by
        norm_num [coefficient, Nat.factorial, List.replicate_succ]
        ring
      _ = _ := by rw [he]; simp [coefficient]
  rw [defect, hw, hr]
  simp only [Complex.ofReal_re, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.re_ofNat]
  ring

theorem strict_coefficient (hm : RegularLaw μ)
    (hk : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ u : Fin 4 → RealTest, IsQuartet u →
      fourthCumulant μ e u < 0)
    (ha : Valid A) (hf : Window f) (hne : f ≠ 0) :
    2 * coefficient μ (A + fun _ => f) 2 ≠ coefficient μ (A + fun _ => f) 1 ^ 2 := by
  let B : Source := A + fun _ => f
  have hb : Valid B := fun i => window_add (ha i) hf
  have hp : 0 < defect μ (B 0) (B 0) (B 1) (B 1) :=
    (hm.defect_strict hk hf hne).trans_le (hm.defect_increment (ha 0) (ha 1) hf)
  exact fun he => hp.ne' (defect_zero hm hb he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
