module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Rapid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A form may vary with the precision. The exponential cost of its bound does not depend on the operator approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set Filter Real
open Blend (Affine Prepared Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace fwdDiff Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H} {F : H → ℝ} {P r t B : ℝ}
    {Y Z : H →L[ℂ] H} {n k : ℕ}

variable {X : ℝ → H} {f : ℝ → ℝ} {ε u : ℝ}

def Criterion (M : VonNeumannAlgebra H) (Ω : H) (X : ℝ → H) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) 1, ∃ P : ℝ, 1 ≤ P ∧ ∀ t ∈ Ioo (0:ℝ) 1, ∃ U ∈ 𝓝 u,
    ∀ᶠ n : ℕ in atTop, ∃ F r, Affine M Ω F ∧ Price M Ω F (P^n) r ∧
      ∀ s ∈ U, ∃ Y ∈ M.commutant, ‖Y Ω‖ = 1 ∧ ‖X s - Y Ω‖ ≤ t^n ∧
        r^2*‖Y‖ ≤ t^n ∧ |f s - F (Y Ω)| ≤ ε^n

theorem assemble {a b : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hy : ∃ y : ℕ → H, (fwdDiff (1:ℕ))^[n] y = 0 ∧
      ∀ i ≤ 4*n, ‖X (a+(i:ℝ)*b) - y i‖ ≤ (t/2)^n)
    (hn : 1 ≤ n)
    (h : ∀ i ≤ 4*n, ∃ Y ∈ M.commutant, ‖Y Ω‖ = 1 ∧
      ‖X (a+(i:ℝ)*b)-Y Ω‖ ≤ (t/2)^n ∧ r^2*‖Y‖ ≤ (t/2)^n ∧
      |f (a+(i:ℝ)*b) - F (Y Ω)| ≤ ε^n) :
    ∃ Y, Grid M Ω Y n r (t^n) ∧ ∀ i ≤ 4*n, |line f a b i - F (Y i Ω)| ≤ ε^n := by
  classical
  obtain ⟨y,hz,he⟩ := hy
  choose A hA h₁ h₂ h₃ h₄ using h
  let Y := fun i => A (min i (4*n)) (min_le_right ..)
  have eq (i : ℕ) (hi : i ≤ 4*n) : Y i = A i hi := by simp [Y,min_eq_left hi]
  refine ⟨Y,⟨pow_pos ht.1 _,pow_le_one₀ ht.1.le ht.2.le,fun i => hA _ (min_le_right i (4*n)),?_,?_,⟨y,hz,?_⟩⟩,?_⟩
  · exact fun i _ => (h₁ _ (min_le_right i (4*n))).le
  · exact fun i _ => (h₃ _ (min_le_right i (4*n))).trans (pow_le_pow_left₀ (half_pos ht.1).le (half_le_self ht.1.le) _)
  · intro i hi
    rw [eq i hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X (a+(i:ℝ)*b)) _).trans ?_
    rw [norm_sub_rev]
    refine (add_le_add (h₂ i hi) (he i hi)).trans ?_
    rw [← two_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (pow_nonneg ht.1.le _)
  intro i hi
  rw [eq i hi]
  exact h₄ i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
