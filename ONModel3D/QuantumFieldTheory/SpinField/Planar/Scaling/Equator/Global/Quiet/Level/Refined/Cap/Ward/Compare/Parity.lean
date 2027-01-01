module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Sector
import Mathlib.Tactic.Linarith

/-! Eliminate the low scalar, including the threshold, by the internal
half-turn and the vacuum row of the physical sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare

open Critical hiding halfTurn
open NonGaussian (betaChi)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Annulus.Symmetry
open Stress.Shear.Positive (vacuum)
open Stress.Insertion.Radial (Band Primary)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {x : space Q Δ}
    {ν : Collision.State} {S : LatticeFamily} {f : RealTest}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

structure Centered (s : Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (x : space Q Δ) : Prop where
  fixed : action s ho halfTurn x = x
  vacuum_zero : ⟪x,Stress.Shear.Positive.vacuum (normalizedKernel Q) Δ⟫ = 0

theorem low_band (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hlo : 1/2 < Δ) (hx : Centered s ho x) :
    x ∈ (Band K₁ Δ 1)ᗮ := by
  obtain ⟨ha⟩ := Physical.sample hν hS hf hQ s
  exact Physical.Vacuum.perp s ho ha (by linarith only [hlo]) (by linarith only [hlo])
    hx.fixed hx.vacuum_zero

theorem low (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hlo : 1/2 < Δ) (hx : Centered s ho x)
    (hd : d ≤ 1) (v : Primary K₁ Δ d) : ⟪x,v.val⟫ = 0 :=
  ((Band K₁ Δ 1).mem_orthogonal' _).mp (low_band s ho hν hS hf hQ hlo hx)
    _ (Stress.Insertion.Radial.band_mono hd v.property.1.band)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
