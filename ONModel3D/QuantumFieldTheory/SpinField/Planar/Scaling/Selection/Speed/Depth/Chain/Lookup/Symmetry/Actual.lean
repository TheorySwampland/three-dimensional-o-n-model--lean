module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! The limiting field probabilities inherit the action of the actual
lookup on every translate of the common finite alphabet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory NonGaussian Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] {ρ : Group3 →* Equiv.Perm A}
    {q r m n : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d freq z t L H ξ : ℝ} {g : ↥(box n) → RealTest}
    {h : Tag.Fits ν ε f R e d} {W : Reader (A × Tag.Bits)}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

theorem actual (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hD : Approximation (Normalize.table ↥(box n) t (Tag.channel e R freq)) L H ξ D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hw : Letter.Packet.Sensor.Approaches (μ.map (fun ω => c.val • ω))
      (fun j => (Letter.Packet.Sensor.step Δ (Lookup.channel ψ f g m z D))^[j]
        (reader h ψ freq)) W) :
    Letter.Packet.Field.Symmetry.Almost (bits ρ) (μ.map (fun ω => c.val • ω)) W := by
  refine Letter.Packet.Field.Symmetry.limit (Sphere.conformal_map hΔ c.val) (fun u =>
    Omit.transform_preserving hΔ (Equator.Rigid.cluster_orthogonal hν hS hμ) u c.val) ?_ hw
  exact fun j => (Letter.Packet.Field.Symmetry.initial h ha hi freq).iterate
    (Lookup.interior ψ f g m z D) (kernel ha hi hg hD m z) Δ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
