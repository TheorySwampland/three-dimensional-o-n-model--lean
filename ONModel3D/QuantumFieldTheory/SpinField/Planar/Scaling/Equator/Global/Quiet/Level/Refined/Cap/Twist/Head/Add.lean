module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Add the fixed and finite mesh readings on the same preparation algebra. A single base pays for the two dyadic powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω : H} {F J : H → ℝ} {C D E : ℝ} {m n N : ℕ}

theorem add (hf : Fast.Test B Ω F C m) (hg : Fast.Test B Ω J D m)
    (h : C+D ≤ E) : Fast.Test B Ω (fun x => F x + J x) E m := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x hx r hr
    rw [hf.affine.scale hx r hr,hg.affine.scale hx r hr,mul_add]
  · intro x y z w hx hy hz hw ht
    linarith only [hf.affine.pair hx hy hz hw ht,hg.affine.pair hx hy hz hw ht]
  · intro r hr Y hY hn hx
    refine (abs_add_le ..).trans ((add_le_add (hf.bound r hr Y hY hn hx)
      (hg.bound r hr Y hY hn hx)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hr) _)
  intro x hx V A hv hp ht
  exact (hf.stable x hx hv hp ht).add (hg.stable x hx hv hp ht)

theorem combine (hC : 1 ≤ C) (hD : 1 ≤ D) (hn : N+2 ≤ n)
    (hf : Fast.Test B Ω F (C^N) m) (hg : Fast.Test B Ω J (D^n) m) :
    Fast.Test B Ω (fun x => F x + J x) ((2*max C D)^n) m := by
  have hx := (pow_le_pow_right₀ hC (by omega : N ≤ n)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hC) (le_max_left C D) n)
  have hy := pow_le_pow_left₀ (zero_le_one.trans hD) (le_max_right C D) n
  apply add hf hg
  refine (add_le_add hx hy).trans ?_
  rw [← two_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ n))
    (pow_nonneg ((zero_le_one.trans hC).trans (le_max_left ..)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
