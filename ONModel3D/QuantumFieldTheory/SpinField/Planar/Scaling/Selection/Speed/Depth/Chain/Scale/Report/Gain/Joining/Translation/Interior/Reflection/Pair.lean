module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
import Mathlib.Tactic.FinCases

/-! A magnetic pair with arbitrary separation and two allowed local units is a physical input whenever its protected balls are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Network Network.Flow
open Network.Flow.Room (Proper)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Selection.Letter.Period.Magnetic.Short (Cloud locations units)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Insertion (depth colorAt)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {d s a : Spacing} {w : Flow.Family} {x y : Point 2}

set_option maxHeartbeats 950000

theorem pair_plain (d a s : Spacing) : Plain (pairAt d a s) := by
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

theorem axis_radius (d : Spacing) :
    QFTInfra.Foundation.radius (0 - (Pi.single 0 d.val : Point 2)) = d.val := by
  rw [Network.Flow.radius_flip,sub_zero]
  simp [QFTInfra.Foundation.radius,Pi.single_apply,Real.sqrt_sq d.property.le]

theorem pair_proper (ha : F.period^F.octave a.val = a.val)
    (hs : ∃ l : ℤ, s.val = F.period^l) (hd : F.protect*a.val + F.protect*s.val < d.val) :
    Proper F (pairAt d a s) := by
  obtain ⟨l,hl⟩ := hs
  constructor
  · have h : Free F.protect F.ratio.val (.inl (0,a,0)) (.inl (Pi.single 0 d.val,s,0)) :=
      Or.inl (hd.trans_eq (axis_radius d).symm)
    intro i j hij
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ha
  exact Slot.tuned_of_power F hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
