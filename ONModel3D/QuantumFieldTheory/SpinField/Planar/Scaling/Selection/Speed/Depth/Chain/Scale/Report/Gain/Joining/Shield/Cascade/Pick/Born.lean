module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Result

/-! Take a single scale threshold before choosing the family of centers, lengths or tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick

open Critical MeasureTheory Finset
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open Radial.Magnetic.Word.Restore.Product (Position Spot Wide reach reach_pos reach_le)
open scoped Classical

local notation "Φ" => Field 2

variable {I : Type} {d : I → ℕ} {S : Finset (Position d)} {t : ℝ}
    {p : I → Spot} {R : Position d → Spacing} {f : Position d → Φ → ℝ}

open Real (exp)
open NonGaussian Letter.Packet.Field

variable {Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D ε Δ : ℝ} {R₀ : LatticeFamily} {u : RealTest}

theorem allowed (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField R₀) (hu : u ≠ 0) (hQ : Q ∈ clusterLaws ν R₀ u)
    (hD : 0 < D) (hε : 0 < ε) :
    ∃ t₀ ≥ (100:ℝ), ∀ t ≥ t₀, Allowed (normalizedLaw Q) t D ε := by
  obtain ⟨T,_,ht⟩ := estimate s hν hS hu hQ hD hε
  refine ⟨max 100 T,le_max_left _ _,?_⟩
  intro t h₀ I d p R S f h hw hf
  exact h.enumerate (ν := ν) hw (joint s hν hS hu hQ)
    (ht t ((le_max_right _ _).trans h₀)) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick
end
