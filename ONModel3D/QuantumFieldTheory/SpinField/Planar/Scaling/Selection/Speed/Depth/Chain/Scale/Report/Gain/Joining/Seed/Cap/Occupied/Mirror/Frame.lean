module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Scale

/-! Use the original lattice unit and the chart dilation simultaneously on the two reflected records. -/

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

theorem shrink_after (Δ : ℝ) (m : ℕ) (ω : Field 2) : shrink Δ m (D Δ m ω) = ω := by
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hb : (width m:ℝ)^3 / (width m:ℝ)^Δ ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hw.ne') (Real.rpow_pos_of_pos hw Δ).ne'
  apply ContinuousLinearMap.ext
  intro f
  have hf : Dilation.pull (wide m) (Dilation.pull (reciprocalWidth m) f) = f := by
    apply SchwartzMap.ext
    intro x
    change f ((width m:ℝ)⁻¹ • (width m:ℝ) • x) = _
    rw [inv_smul_smul₀ hw.ne']
  change ((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • (((width m:ℝ)^3 / (width m:ℝ)^Δ) •
    ω (Dilation.pull (wide m) (Dilation.pull (reciprocalWidth m) f))) = _
  rw [hf,inv_smul_smul₀ hb]

def recenter (Δ : ℝ) (m R : ℕ) (v : Site) (N : ℕ) :=
  center Δ m (Square.size (m+R+1)) v ∘ D Δ m ∘ D Δ N

def record (Δ : ℝ) (m R : ℕ) (v : Site) (N : ℕ) :=
  Reference.Reflection.read (reflectedAt Δ) ∘ recenter Δ m R v N

def other (Δ : ℝ) (m R : ℕ) (v : Site) (N : ℕ) :=
  Reference.Reflection.read direct ∘ recenter Δ m R v N

theorem preserving (hΔ : Stress.ConformalLaw Q Δ) (m R : ℕ) (v : Site) (N : ℕ) :
    MeasurePreserving (recenter Δ m R v N) (normalizedLaw Q).toMeasure
      (normalizedLaw Q).toMeasure := by
  exact (center_preserving hΔ _ _ _).comp
    ((Selection.Letter.Packet.Sensor.preserving (Sphere.conformal_map hΔ _) _).comp
    (Selection.Letter.Packet.Sensor.preserving (Sphere.conformal_map hΔ _) _))

theorem radial_positive (hP : Sphere.Positive Q Δ) (hΔ : Stress.ConformalLaw Q Δ) :
    FinitePositive (normalizedLaw Q) direct (reflectedAt Δ) :=
  radial (Sphere.positive_map hP _) (Sphere.conformal_map hΔ _) Prod.fst
    (f := fun i : Probe => i.2.val) (fun i => i.2.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
