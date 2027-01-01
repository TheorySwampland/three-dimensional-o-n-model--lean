module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift

/-! Keep every accepted letter transition in the survey, including
its final complete report, also on the one-step restart side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter
open Meet.Weight (actual)
open scoped Classical

variable {l : Filter ℕ} {w D : ℕ → ℝ} {P : ℕ → Prop}

theorem passage (h : Common l w D) (hw : Meet.PositiveScale l w) (hp : ∀ᶠ n in l, P n) :
    ∀ᶠ n in l, ∀ j ≤ actual w D n, ∀ d ≤ j,
      let a := Depth.move (-(j:ℤ)) (n+d)
      a+j = n+d ∧ ∀ i, a ≤ i → i ≤ a+j → P i := by
  filter_upwards [h.contains hw hp 1] with n hn j hj d hd
  rw [one_mul] at hn
  have h₁ : j < reach P n := hj.trans_lt (Nat.cast_lt.mp hn)
  have h₂ := h₁.trans_le (reach_le_index _ _)
  intro a
  have he : a+j = n+d := by unfold a Depth.move; omega
  refine ⟨he,fun i hi h' => inside (lt_of_le_of_lt ?_ h₁)⟩
  unfold Nat.dist
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
