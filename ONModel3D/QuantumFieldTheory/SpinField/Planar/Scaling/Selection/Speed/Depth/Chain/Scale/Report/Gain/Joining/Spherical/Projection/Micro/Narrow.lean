module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain

/-! Move each point by the spatial factor and each unit by the independent period factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Network.Flow.Slot (Local)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}

def narrow (s : ℝ) (a : Spacing) (i : Item) : Item :=
  .inl (s • i.pin.1,a*i.pin.2.1,i.pin.2.2)

def shrink (s : ℝ) (a : Spacing) (w : Family) : Family :=
  ⟨w.1,narrow s a ∘ w.2⟩

theorem narrow_center (s : ℝ) (a : Spacing) (i : Item) :
    (narrow s a i).center = s • i.center := by cases i <;> rfl

theorem narrow_first (s : ℝ) (a : Spacing) (i : Item) :
    (narrow s a i).first = a.val * i.first := by cases i <;> rfl

theorem narrow_last (s : ℝ) (a : Spacing) (B : ℝ) (i : Item) :
    (narrow s a i).last B = a.val * i.first := narrow_first s a i

theorem plain (s : ℝ) (a : Spacing) (w : Family) : Plain (shrink s a w) := fun _ => rfl

theorem tuned {w : Family} (s : ℝ) (ht : ∃ l : ℤ, a.val = F.period^l) (hw : F.Tuned w) :
    F.Tuned (shrink s a w) := by
  obtain ⟨l,hl⟩ := ht
  intro i
  refine Slot.tuned_of_power F (p := l + F.octave (w.2 i).first) ?_
  change (narrow s a (w.2 i)).first = _
  rw [narrow_first,hl,zpow_add₀ F.period_pos.ne',hw i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
