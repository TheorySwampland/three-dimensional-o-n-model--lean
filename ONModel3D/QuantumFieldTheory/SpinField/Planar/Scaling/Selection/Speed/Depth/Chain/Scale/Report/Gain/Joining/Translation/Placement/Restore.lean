module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Scale

/-! The inverse dilation recovers the previous adjusted magnetic field on the original coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

open Experiment.Reading (shrink reciprocalWidth)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Field (adjusted factor_limit)
open Carrier.Spin.Joint (readerScale readerScale_limit readerScale_eq)
open Recovery.Plane (Realization)
variable {Δ : ℝ} {k : ℕ} {j : ℕ → ℕ}

theorem undo (Δ : ℝ) (m : ℕ) (ω : Field 2) : shrink Δ m (Selection.Letter.Packet.Sensor.D Δ m ω) = ω := by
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
  rw [inv_smul_smul₀ hb,hf]

theorem shrink_field (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (Δ : ℝ) (m L k : ℕ) (σ : SpinConfiguration 2) :
    (shrink Δ m)^[k] (Recovery.Layer.Match.Sphere.sample ν S L σ) =
    adjusted ν S Δ m k L σ := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply,adjusted,Selection.Letter.Packet.Field.factor,one_smul]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,← Selection.Letter.Packet.Field.reduce hν hS Δ m k,undo]

theorem shrink_preserves (hΔ : Stress.ConformalLaw Q Δ) (m k : ℕ) :
    MeasurePreserving ((shrink Δ m)^[k]) (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (Experiment.Reading.preserving hΔ m).comp ih

theorem shrink_pulls (Δ : ℝ) (m k : ℕ) : Pulls ((shrink Δ m)^[k]) := by
  induction k with
  | zero => exact fun f => ⟨f,fun _ => rfl⟩
  | succ k ih =>
    intro f
    let q := ((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • Dilation.pull (reciprocalWidth m) f
    obtain ⟨g,hg⟩ := ih q
    refine ⟨g,fun ω => ?_⟩
    rw [Function.iterate_succ_apply',← hg]
    unfold q
    rw [map_smul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
