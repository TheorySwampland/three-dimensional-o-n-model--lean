module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Positive

/-! View each actual panel at a constant parameter. Its forecasts
and its total are the real measured forecasts and total, including
every single-leg reference choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference Profile WordJet PowerSeries
open Meet.Mixing (mean)
open scoped Classical

variable {A : Type} (T : Panel A) (u : T.Test → ℝ)

def fixedTest (f : T.Test) (_ : ℝ) : Direction := C (u f)

theorem fixed_base : base ∘ fixedTest T u = u := by
  funext f
  simp only [Function.comp_apply,base,fixedTest,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

theorem fixed_graded (f : T.Test) : Arm.Graded (fixedTest T u f) :=
  Arm.Graded.constant _

theorem fixed_positive (hp : T.Positive u) : T.Positive (base ∘ fixedTest T u) := by
  rw [fixed_base]
  exact hp

def frozen (hp : T.Positive u) : Table :=
  (T.ordinary (fixedTest T u) u (fixed_graded T u) (fixed_positive T u hp) hp).table 0

theorem frozen_score (hp : T.Positive u) (o : T.Ω) (i : T.I) :
    ((frozen T u hp).leg o i).F = T.score u o i :=
  T.end_score ..

theorem frozen_restore (hp : T.Positive u) {z B L c : ℝ} {J : ℕ}
    (h : Meet.Marker.Restored (frozen T u hp) z J B L c) :
    T.Restores u z J B L c := by
  constructor
  · have he := h.subword
    change Subword T.atoms (fun o => u (T.joint o)) T.legs
      (fun o i => ((frozen T u hp).leg o i).F) (2*B) at he
    simpa only [frozen_score] using he
  rw [← T.end_total (fixedTest T u) u (fixed_graded T u) (fixed_positive T u hp) hp 0]
  exact h.ordinary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
