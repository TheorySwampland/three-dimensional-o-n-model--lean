module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Grid

/-! The two choices at each magnetic slot. Each real coefficient has
absolute value bounded by one independently of the lattice positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color

open Critical
open StatisticalMechanics.PhaseDiagram
open Reheat.Reconstruction (ends)

theorem expand (k : ℕ) : ∃ d : (Fin (k+k) → Fin 2) → ℝ,
    (∀ c, |d c| ≤ 1) ∧ ∀ (x : Fin (k+k) → Site) (σ : SpinConfiguration 2),
      XY.re (gridWord x (fun i => XY.point (σ i))) =
        ∑ c, d c * ∏ i, (σ (x i)).val (c i) := by
  refine ⟨Heat.Sign.coefficient (ends k),?_,fun x σ => ?_⟩
  · have hp (b i) : ‖Heat.Sign.phase b i‖ = 1 := by
      unfold Heat.Sign.phase
      split_ifs <;> simp
    intro c
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_prod]; simp [hp])
  rw [gridWord_eq]
  exact Heat.Sign.expand _ x σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color
end
