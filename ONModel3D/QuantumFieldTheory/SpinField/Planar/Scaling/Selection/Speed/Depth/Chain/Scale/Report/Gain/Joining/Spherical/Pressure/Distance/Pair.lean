module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy.Restriction

/-! Comparison hypotheses for restricting complex weighted estimates to real input and output spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Spherical.Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {I : V →L[ℝ] ↥(c.space ℂ G)} {P : ↥(d.space ℂ H) →L[ℝ] W}
    {U : V ≃L[ℝ] V} {T : W ≃L[ℝ] W}

def Input (I : V → ↥(c.space ℂ G)) (U : V ≃L[ℝ] V) (r : X → ℝ) :=
  ∀ x, Weighted r (I x) ‖U x‖

def Output (P : ↥(d.space ℂ H) → W) (T : W ≃L[ℝ] W) (s : Y → ℝ) :=
  ∀ z B, 0 ≤ B → Weighted s z B → ‖T (P z)‖ ≤ B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
