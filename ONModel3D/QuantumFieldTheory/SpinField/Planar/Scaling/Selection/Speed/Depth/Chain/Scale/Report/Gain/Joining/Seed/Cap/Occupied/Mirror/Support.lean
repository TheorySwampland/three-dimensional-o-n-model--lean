module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Component

/-! Recover arbitrary compact magnetic tests exterior to the physical cap in the coordinates of the selected chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference
open Reference.Reflection (FinitePositive)
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter.Restart (wide)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m N R K : ℕ} {v i : Site}
    {f g : (Probe → ℝ) → ℝ}

open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior.Ball (Compact)
local notation "Win" => Recovery.Strong.Magnetic.Window

def exterior (m R : ℕ) (v : Site) (N : ℕ) :=
  {x : Point 2 | (width N:ℝ) • x ∈ Inversion.outside v (Square.size (m+R+1))}

def expand (f : Win (exterior m R v N)) :
    Compact (Inversion.outside v (Square.size (m+R+1))) := by
  refine ⟨Dilation.pull (reciprocalWidth N) f.val,?_,?_⟩
  · exact f.property.1.comp_smul (reciprocalWidth N).property.ne'
  intro x hx
  change f.val ((width N:ℝ)⁻¹ • x) = 0
  by_contra h
  have hh := f.property.2 (subset_tsupport _ h)
  apply hx
  change (width N:ℝ) • (width N:ℝ)⁻¹ • x ∈ Inversion.outside v (Square.size (m+R+1)) at hh
  rwa [smul_inv_smul₀ (Nat.cast_pos.mpr (width_pos N) : 0 < (width N:ℝ)).ne'] at hh

def value (Δ : ℝ) (f : Win (exterior m R v N)) (p : Probe → ℝ) :=
  (Inversion.amount Δ N)⁻¹ * Inversion.decode Δ m (Square.size (m+R+1)) v p (expand f)

theorem measurable_value (Δ : ℝ) (f : Win (exterior m R v N)) :
    Measurable (value Δ f) :=
  ((measurable_pi_apply (expand f)).comp (Inversion.measurable_decode ..)).const_mul _

theorem value_record (Δ : ℝ) (f : Win (exterior m R v N)) (ω : Field 2) :
    value Δ f (record Δ m R v N ω) = ω f.val := by
  simp only [value,record,recenter,Function.comp_apply,Inversion.decode_center,shrink_after]
  exact congrArg (fun z : Field 2 => z f.val) (shrink_after Δ N ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
