module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Action

/-! The physical trigonometric marks carry the full signed action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)

variable {A : Type}

def Colored (β : Group3 →* Equiv.Perm A) (μ : Fin 2 → A → ℝ) : Prop :=
  ∀ a : Group3, ∀ i z, μ (a.2.perm i) (β a z) = a.2.sign i * μ i z

theorem tagged (β : Group3 →* Equiv.Perm A) (ζ : ℝ) :
    Colored (bits β) (fun i z => ζ * Tag.mark i z) := by
  intro a i z
  dsimp only
  have he := Recovery.Letter.Restart.Symmetry.mark (β a) a.2 i (bits β a z)
  change Tag.mark i ((bits β a).symm (bits β a z)) = _ at he
  rw [Equiv.symm_apply_apply] at he
  rw [he,mul_left_comm (a.2.sign i),← mul_assoc (a.2.sign i),← pow_two,a.2.sign_sq,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
