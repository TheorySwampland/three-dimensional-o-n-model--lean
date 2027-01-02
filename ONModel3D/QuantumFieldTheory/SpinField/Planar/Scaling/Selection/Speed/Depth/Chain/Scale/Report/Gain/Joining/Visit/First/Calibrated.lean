module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Device

/-! Keep the exact generating function of the finite trials along with the common reflection and decay bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Critical
open scoped Topology

variable {I : Type} [Fintype I] {a : Schedule} {d τ C : ℝ} {Q : FieldLaw 2}
    {M : SpinTest 2 → ℝ} {p : Seminorm ℝ (SpinTest 2)}
    {s : Atlas.Resolution} {O : Atlas.Instrument s I}

def Calibrated (Q : FieldLaw 2) (p : Seminorm ℝ (SpinTest 2))
    (C : ℝ) (M : SpinTest 2 → ℝ) : Prop :=
  ∃ (I X : Type) (_ : Fintype I) (_ : MetricSpace X) (R : Mesh I X)
    (L : Tilt.Calibration (R.trial Q) p M),
      L.C ≤ C ∧ ∃ A ≥ 0, ∃ τ > 0, R.Decay p A τ

theorem Calibrated.of_fits (hd : a.d₀ ≤ d) (hp : Continuous p)
    (ha : 0 ≤ a.D) (ht : 0 < τ)
    (h : ∀ᶠ N in atTop, ∃ x : Sample O N, x.Fits a Q p d τ M) :
    Calibrated Q p a.ceiling M := by
  obtain ⟨Y,⟨L,hL⟩,he⟩ := assemble hd hp h
  exact ⟨I,Atlas.Space,_,_,Sample.mesh Y,L,hL.le,a.D,ha,τ,ht,he⟩

theorem Calibrated.experiment (h : Calibrated Q p C M) : Experiment Q p C (line M) := by
  obtain ⟨I,X,hI,hX,R,L,hL,he⟩ := h
  exact ⟨I,X,hI,hX,R,M,L,hL,fun _ => .rfl,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
