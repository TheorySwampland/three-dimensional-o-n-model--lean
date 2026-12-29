module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Sector

/-! Center an actual local observable in the normalized law.
Half-turn invariance alone then gives the endpoint decay with
two magnetic powers, for every radius in the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Annulus.Symmetry (halfTurn action)
open Annulus.Symmetry.Physical (sample)
open Annulus.Symmetry.Physical.Vacuum (mean perp decay)
open NonGaussian (betaChi)
open Stress.Shear.Positive (vacuum)
variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest}
    {H : Field 2 → ℝ} {r : Spacing}

theorem Local.vacuum (h : Local r H) (s : Field.Radial.System Q Δ) :
    ⟪h.read s,vacuum (normalizedKernel Q) Δ⟫ =
      ∫ ω, H ω ∂(normalizedLaw Q).toMeasure :=
  mean s h

theorem Local.half (h : Local r H) (s : Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (he : H ∘ Meet.Restart.Tagged.Omit.transform Symmetry.halfTurn =ᵐ[(normalizedLaw Q).toMeasure] H) :
    action s ho halfTurn (h.read s) = h.read s := by
  have hv : (h.transform halfTurn).vector s = h.vector s := Subtype.ext (Lp.ext
    (((h.transform halfTurn).represents s).trans (he.trans (h.represents s).symm)))
  rw [← h.read_transform s ho,Local.read,hv]
  rfl

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (s : Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (hΔ : 0 < Δ)
    (he : H ∘ Meet.Restart.Tagged.Omit.transform Symmetry.halfTurn =ᵐ[(normalizedLaw Q).toMeasure] H)
    (hz : (∫ ω, H ω ∂(normalizedLaw Q).toMeasure) = 0)
include hν hS hf hQ ho hΔ he hz

theorem Local.even_perp (h : Local r H) (hp : p < 2*Δ) :
    h.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ p)ᗮ := by
  obtain ⟨w⟩ := sample hν hS hf hQ s
  exact perp s ho w hΔ hp (h.half s ho he) ((h.vacuum s).trans hz)

theorem Local.even_decay (h : Local r H) (ht : UnitRadius t) :
    ‖flow (magneticExtension (normalizedKernel Q)) Δ t (h.read s)‖ ≤ t^(2*Δ) * ‖h.read s‖ := by
  obtain ⟨w⟩ := sample hν hS hf hQ s
  exact decay s ho w hΔ (h.half s ho he) ((h.vacuum s).trans hz) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
