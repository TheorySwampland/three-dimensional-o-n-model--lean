module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Expansion

/-! Strictness for three identical labels, and then for a repeated
window on each side by Cauchy–Schwarz. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {f g : RealTest}

/-- Three equal windows make all three complex charge defects equal. -/
theorem Input.defect_strict (h : Input ν S z μ Δ) (hf : Window f) (hf' : f ≠ 0)
    (hg : Window g) (hg' : g ≠ 0) : 0 < defect μ f f f g := by
  have he : ‖(EuclideanSpace.single (0 : Fin 2) 1 : SpinSpace 2)‖ = 1 :=
    (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  have hq : IsQuartet ![f,f,f,g] := by
    intro i
    fin_cases i
    · exact ⟨hf', hf.2⟩
    · exact ⟨hf', hf.2⟩
    · exact ⟨hf', hf.2⟩
    · exact ⟨hg', hg.2⟩
  have hc := h.cumulant_defect hf hf hf hg
  rw [defect_swap μ f g f f] at hc
  linarith only [hc, h.strict _ he _ hq]

/-- Strictness on two distinct windows also holds when their supports
are disjoint. -/
theorem Input.defect_double_strict (h : Input ν S z μ Δ) (hf : Window f) (hf' : f ≠ 0)
    (hg : Window g) (hg' : g ≠ 0) : 0 < defect μ f f g g :=
  pos_of_mul_pos_right ((sq_pos_of_pos (h.defect_strict hf hf' hg hg')).trans_le
    (h.defect_fixed_sq_le hf hf.1 hg.1)) (h.defect_nonneg hf hf hf hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
