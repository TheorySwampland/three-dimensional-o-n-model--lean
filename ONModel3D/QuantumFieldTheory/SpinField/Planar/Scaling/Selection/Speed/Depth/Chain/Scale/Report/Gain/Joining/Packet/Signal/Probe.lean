module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Choice

/-! The scaled probe retains its unit variance and reads the actual sine marker with the original frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (normed_integral)
open Stress NonGaussian QFTInfra.Foundation
open Meet.Restart.Tagged (reader)

variable {Q : FieldLaw 2} {Δ : ℝ} {c : Spacing}

theorem probe_normalized (hg : 0 < gain Q)
    (hp : Pack.Probe (Q.map fun ω => c.val • ω) ψ) :
    Pack.Probe (normalizedLaw Q) (probe Q c ψ) := by
  let r := c.val/gain Q
  have hr := div_pos c.property hg
  refine ⟨mul_pos hr hp.positive,fun x => mul_nonneg hr.le (hp.nonneg x),?_,?_,?_⟩
  · exact hp.compact.comp_left (g := fun y => r*y) (mul_zero _)
  · intro x hx
    change r * ψ x = 0
    rw [hp.margin x hx,mul_zero]
  refine Eq.trans ?_ hp.normalized
  refine Eq.trans ?_ (normed_integral (f := fun ω => (ω (componentTest 0 ψ))^2) c hg
    ((continuous_eval_const _).measurable.pow_const _))
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [probe,componentTest,map_smul]
  rfl

theorem reference {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hg : 0 < gain Q) (hψ : Pack.Probe (normalizedLaw Q) ψ) :
    ∃ a > (0:ℝ), ∀ s : Spacing, s.val ≤ 1 →
      a * s.val ^ (2*Δ) ≤ Sphere.form (normalizedLaw Q) Δ s
        ((Sphere.magnetic ψ).anchor Δ) ((Sphere.magnetic ψ).anchor Δ) :=
  Sphere.magnetic_reference (c := ⟨gain Q,hg⟩) hν hS hp hQ hΔ (Meet.Restart.scales hΔ)
    (Sphere.positive_map (Sphere.positive hν hS hp hQ hΔ) (gain Q)) hψ

theorem marker {ν : ProbabilityMeasure (SpinConfiguration 2)}
    [MeasurableSpace A] {q r : ℕ} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → UniqueCFT.Report.Law A} {e : Tag.Gain}
    {ε d ξ : ℝ} (h : Tag.Fits ν ε f R e d) :
    Spherical.Cell.Marker e (probe Q c ψ) ξ (rebase Q c (reader h ψ ξ)) := by
  intro ω j
  rw [Selection.Letter.Packet.Field.rebase_law,Meet.Restart.Tagged.mark]
  simp only [probe,componentTest,map_smul]
  rfl

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
