module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize a spherical window of odd width without taking a
ratio limit for any lattice observable. The new unit is chosen
so that the equality of rescaled fields is exact on each mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

def zoom (z : Spacing → Spacing) (Δ : ℝ) (R : ℕ) (a : Spacing) : Spacing :=
  ⟨(z (Dilation.mesh (wide R) a)).val * (width R:ℝ)^Δ,
    mul_pos (Subtype.property _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (width_pos _)) _)⟩

theorem zoom_eq (hS : IsRawField S) (σ : Ω) :
    Planar.Recovery.Strong.Mesh.field S (zoom z Δ R) (Meet.Restart.mesh (combine R L)) σ =
      shrink Δ R (Planar.Recovery.Strong.Mesh.field S z (Meet.Restart.mesh L) σ) := by
  have he : Dilation.mesh (reciprocalWidth R) (Meet.Restart.mesh L) = Meet.Restart.mesh (combine R L) :=
    (Recovery.Letter.Unit.mesh_combine ..).symm
  have hf : Dilation.mesh (wide R) (Meet.Restart.mesh (combine R L)) = Meet.Restart.mesh L :=
    Recovery.Letter.Restart.mesh ..
  have hw : 0 < (width R:ℝ) := Nat.cast_pos.mpr (width_pos R)
  have hp := Real.rpow_pos_of_pos hw Δ
  apply ContinuousLinearMap.ext
  intro f
  change ((z (Dilation.mesh (wide R) (Meet.Restart.mesh (combine R L)))).val * (width R:ℝ)^Δ) *
    S (Meet.Restart.mesh (combine R L)) σ f =
    ((width R:ℝ)^3 / (width R:ℝ)^Δ)⁻¹ *
      ((z (Meet.Restart.mesh L)).val * S (Meet.Restart.mesh L) σ (Dilation.pull (reciprocalWidth R) f))
  rw [hf,← he,Dilation.raw hS]
  change (_ * _) * (((width R:ℝ)⁻¹)^3 * _) = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! The lattice translation of a complete coarse word is an
integer translation on the physical terminal chart. Consequently
both the recentering and the zoom commute with the actual sample. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Selection.Letter.Packet.Field.Annulus (move_add move_zero)
open Stress.Fixed.Construction.Mesh.Root

theorem shifted (hS : IsRawField S) (σ : Ω) :
    Planar.Recovery.Strong.Mesh.field S z (Meet.Restart.mesh L) (Seed.Reading.shift m L v σ) =
      Selection.Letter.Packet.Field.Annulus.move (embed (width m • v)) (Planar.Recovery.Strong.Mesh.field S z (Meet.Restart.mesh L) σ) := by
  let j := width m • v
  let b := Block.center 0 L j
  let a := Meet.Restart.mesh L
  have ht := ((lattice_scaled hS z) a).2
  symm
  apply ContinuousLinearMap.ext
  intro f
  have hh := (Equiv.addLeft b).hasSum_iff.mpr (ht σ (f.compSubConstCLM ℝ (embed j)))
  refine (hh.congr_fun ?_).unique (ht (StatisticalMechanics.shift b σ) f)
  intro y
  have hy : (fun i => a.val * ((b+y) i : ℝ)) - embed j = (fun i => a.val * (y i : ℝ)) := by
    funext i
    have hw : (width L:ℝ) ≠ 0 := (Nat.cast_pos.mpr (width_pos L) : 0 < (width L:ℝ)).ne'
    change (width L:ℝ)⁻¹ * ((b+y) i : ℝ) - (j i:ℝ) = (width L:ℝ)⁻¹ * (y i:ℝ)
    have hb : b i = (width L:ℤ) * j i := by
      rw [show b = width L • j from zero_add _,Pi.smul_apply,nsmul_eq_mul]
    rw [Pi.add_apply,hb,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    field_simp
    ring
  simp only [Function.comp_apply,Equiv.coe_addLeft,SchwartzMap.compSubConstCLM_apply,hy,StatisticalMechanics.shift]

def center (Δ : ℝ) (m R : ℕ) (v : Site) := shrink Δ R ∘ Selection.Letter.Packet.Field.Annulus.move (embed (width m • v))

theorem full (hS : IsRawField S) (σ : Ω) :
    Planar.Recovery.Strong.Mesh.field S (zoom z Δ R) (Meet.Restart.mesh (combine R L)) (Seed.Reading.shift m L v σ) =
      center Δ m R v (Planar.Recovery.Strong.Mesh.field S z (Meet.Restart.mesh L) σ) := by
  rw [zoom_eq hS,shifted hS]
  rfl

theorem center_preserving (h : Stress.ConformalLaw Q Δ) (m R : ℕ) (v : Site) :
    MeasurePreserving (center Δ m R v) (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
  (Joining.Experiment.Reading.preserving h R).comp
    (move_preserving (Recovery.Layer.Match.Sphere.conformal_map h _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
