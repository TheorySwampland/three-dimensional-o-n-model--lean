module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Positive

/-! Average the selected coordinate signs in the unnormalized integral.
Sign invariance of the prior permits every orbit to be read from a
representative with nonnegative coordinates on that axis. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open MeasureTheory LeeYang
open FixedCenter.Large.Sign (unit flip flip_hidden average integral_average blind_average)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+}

theorem mean_nonneg {H F : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F)
    (a : Fin N) (hP : ∀ σ, (∀ i, 0 ≤ (σ i).val a) →
      Positive (fun ε => F (flip a ε σ) * Real.exp (H (flip a ε σ)))) :
    0 ≤ LeeYang.mean H F := by
  let G (σ : I → Spin N) := F σ * Real.exp (H σ)
  refine div_nonneg ?_ (LeeYang.partition_pos hH).le
  change 0 ≤ ∫ σ, G σ ∂prior I N
  rw [← integral_average (a := a) (show Continuous G from hF.mul hH.rexp)]
  refine integral_nonneg fun σ => ?_
  let τ : I → ℤˣ := fun i => if 0 ≤ (σ i).val a then 1 else -1
  have hτ (i : I) : 0 ≤ (flip a τ σ i).val a := by
    rw [flip_hidden]
    by_cases hi : 0 ≤ (σ i).val a
    · simp [τ, hi, unit]
    have := (not_le.mp hi).le
    simp [τ, hi, unit, this]
  rw [← blind_average (a := a) G τ σ]
  exact mul_nonneg (inv_nonneg.mpr FixedCenter.Large.Sign.card_pos.le)
    (hP _ hτ).sum_nonneg

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact
