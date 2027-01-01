module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Reading

/-! At unit mark price the graded response is the original response on the same tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : H.Tables} {r : ℕ}

def unitGain (H : Frame τ) (o : H.Tables) : Gain H o where
  a := 1
  one := le_rfl
  sheet := o
  base := by
    ext i
    change ((1:ℝ)⁻¹)^total i.2.val * o i = _
    simp

def unitReading (s : H.Quantity o (Family × Fin r)) :
    Gain.Reading (unitGain H o) s where
  symbol := s
  weight := rfl
  form V p _ := by
    have he : boost 1 V = V := by funext w; simp [boost]
    change s.form (boost 1 V) p = (1:ℝ)^_ * _
    rw [he,one_pow,one_mul]

theorem unit_project (x : Joint.Space F H) : (unitGain H o).project F x = x := by
  refine Joint.ext ((unitGain H o).project_left x) ?_
  rw [Gain.project_right]
  ext i
  rw [Gain.down_apply]
  simp [unitGain]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
