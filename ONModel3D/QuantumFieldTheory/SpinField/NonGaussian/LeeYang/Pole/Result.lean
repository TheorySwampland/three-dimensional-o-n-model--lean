module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Cumulant

/-! A finite-graph one-leg comparison from the first two odd coefficients. Both profiles may vanish at arbitrary sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

open StatisticalMechanics.LeeYang
open MvPolynomial (affineLineRestriction)
variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {x e v : Axis I N → ℝ}
    {P : ℕ → MvPolynomial (Axis I N) ℝ} {M : ℝ} {H : (I → Spin N) → ℝ}
    {f g : I → ℝ}

theorem insert_values (y : ℕ → ℝ) :
    insertCoeff y 0 = 0 ∧ insertCoeff y 1 = -y 1 ∧ insertCoeff y 3 = y 3 / 6 := by
  norm_num [insertCoeff,momentCoeff,Nat.factorial,neg_sq,Complex.I_sq,
    Even.neg_pow (by decide : Even 4),Complex.I_pow_four]

theorem mixed_bound {u y : ℕ → ℝ} (hm : HasSplitApproximation u)
    (h : Bounded (charCoeff u) (insertCoeff y)) :
    u 2/2 * y 1 - y 3/6 ≤ Real.sqrt ((3*u 2^2 - u 4)/6) * y 1 := by
  obtain ⟨hz,h₁,h₃⟩ := insert_values y
  have hp : charCoeff u 2 = -(u 2/2) := by
    rw [charCoeff_even u 1]
    norm_num [momentCoeff,Nat.factorial]
  rw [Bounded,first,third,hz,h₁,h₃,charCoeff_odd u 0,hp,hm.powerSum_three,hm.cumulant_four,
    neg_sub] at h
  linarith only [h]

theorem one_leg [Nonempty I] (ha : Admits i H) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    let X := projection f i
    let Y := projection g i
    let v := mean H (fun σ => X σ ^ 2)
    let b := mean H (fun σ => X σ * Y σ)
    v/2 * b - mean H (fun σ => X σ ^ 3 * Y σ)/6 ≤
      Real.sqrt ((3*v^2 - mean H (fun σ => X σ ^ 4))/6) * b := by
  simpa only [pow_one] using mixed_bound (approximation_of_admits ha hf) (projected ha hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
