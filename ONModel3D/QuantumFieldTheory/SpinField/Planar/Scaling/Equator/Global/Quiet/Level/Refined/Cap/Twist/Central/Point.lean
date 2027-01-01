module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Bound
import Mathlib.Tactic.Linarith

/-! Select one real vector for all bounded commutant tests at a given accuracy. Its price also controls two adjacent levels of an exponential preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

structure Point (M : VonNeumannAlgebra H) (Ω : H) (F : H → ℝ)
    (A P : ℝ) (m : ℕ) (k : ℝ) (x : H) : Prop where
  norm : ‖x‖ ≤ size A P m k
  tests : ∀ Y ∈ M.commutant,
    ‖⟪x,Y Ω⟫_ℂ - 2 * Echo.value F Ω (Y Ω)‖ ≤ 2 * size A P m k * exp (-accuracy A k) * ‖Y‖

theorem point (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hf : Fast.Test M Ω F P m) (hp : 0 ≤ P) (hA : 1 ≤ A) (hk : 1 ≤ k) :
    ∃ x ∈ (standard u v).toClosedSubmodule, Point M Ω F A P m k x := by
  obtain ⟨x,hx,hn,he⟩ := Conserved.Approximation.approximate u v hf.affine hΩ hf.bound hp
    (hk.trans (accuracy_ge hA hk))
  have hh := fit hA hp hk m
  refine ⟨x,hx,hn.trans hh,fun Y hy => ?_⟩
  rw [value_exact hf.affine ⟨_,hy,rfl⟩,← sub_sub]
  exact (he Y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh zero_le_two) (exp_pos _).le) (norm_nonneg _))

theorem Point.short (h : Point M Ω F A P m k x)
    (hA : 1 ≤ A) (hk : 1 ≤ k) (hy : Y ∈ M.commutant) (hn : ‖Y‖ ≤ exp (A*(k+1))) :
    ‖⟪x,Y Ω⟫_ℂ - 2 * Echo.value F Ω (Y Ω)‖ ≤ 2 * size A P m k * exp (-k) := by
  refine (h.tests _ hy).trans ?_
  rw [mul_assoc (2 * size A P m k)]
  exact mul_le_mul_of_nonneg_left (pays hA hk hn)
    (mul_nonneg zero_le_two ((norm_nonneg _).trans h.norm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
