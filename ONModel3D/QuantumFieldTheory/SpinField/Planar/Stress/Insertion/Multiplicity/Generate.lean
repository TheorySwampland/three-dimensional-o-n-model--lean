module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open scoped InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Either probe generates all entries of the spin-two family by
linear combinations and the three infinitesimal rotations. -/

open StressTensor.Unitarity
open Stress.Visible.Spin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {T W : Family E} {x : E}

theorem generate (hT : Covariant A T) (S : Submodule ℝ E)
    (hX : ∀ u ∈ S, A.X u ∈ S) (hY : ∀ u ∈ S, A.Y u ∈ S)
    (hZ : ∀ u ∈ S, A.Z u ∈ S)
    (h : T 0 1 ∈ S ∨ T 0 0 - T 1 1 ∈ S) :
    ∀ i j, T i j ∈ S := by
  have h₀ : T 0 1 ∈ S := by
    rcases h with h | h
    · exact h
    have he : (1/4:ℝ) • A.X (T 0 0 - T 1 1) = T 0 1 := by
      rw [map_sub,hT.X,hT.X]
      simp [action,hT.symmetric 1 0]
      module
    rw [← he]
    exact S.smul_mem (1/4:ℝ) (hX _ h)
  have h₁ : T 0 2 ∈ S := by simpa [hT.Z,action] using hZ _ h₀
  have h₂ : T 1 2 ∈ S := by simpa [hT.Y,action,hT.symmetric 2 1] using hY _ h₀
  have hd : T 1 1 - T 0 0 ∈ S := by
    simpa [hT.X,action,sub_eq_add_neg] using hX _ h₀
  have hf : T 2 2 - T 0 0 ∈ S := by
    simpa [hT.Y,action,sub_eq_add_neg] using hY _ h₁
  have h₃ : T 0 0 ∈ S := by
    have ht := hT.traceless
    rw [Fin.sum_univ_three] at ht
    have h₄ : T 2 2 = -(T 0 0 + T 1 1) := eq_neg_of_add_eq_zero_right ht
    have he : (-1/3:ℝ) • ((T 1 1 - T 0 0) + (T 2 2 - T 0 0)) = T 0 0 := by
      rw [h₄]
      module
    rw [← he]
    exact S.smul_mem _ (S.add_mem hd hf)
  have h₄ : T 1 1 ∈ S := by simpa using S.add_mem hd h₃
  have h₅ : T 2 2 ∈ S := by simpa using S.add_mem hf h₃
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h₀,h₁,h₂,h₃,h₄,h₅,hT.symmetric 1 0,hT.symmetric 2 0,hT.symmetric 2 1]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
