module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! The signed action is present on the very same field
realization of the fixed reader as in the stationary construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference Meet MeasureTheory NonGaussian Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Letter.Restart.Symmetry
open Recovery.Layer.Match
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] {ρ : Group3 →* Equiv.Perm A}
    {q r m n : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d freq z t : ℝ} {g : ↥(box n) → RealTest}
    {h : Tag.Fits ν ε f R e d} {W : Reader (A × Tag.Bits)}

theorem initial (h : Tag.Fits ν ε f R e d) (ha : Adapted f R ρ) (hi : Invariant ψ)
    (freq : ℝ) : Covariant (bits ρ) (reader h ψ freq) := by
  intro u ω i w
  change (Tag.channel e R freq (Meet.Restart.Vector.read (Tag.tests ψ f)
    ((Omit.transform u ω).comp (Reference.translate i)))).mass ((bits ρ u).symm w) =
      (Tag.channel e R freq (Meet.Restart.Vector.read (Tag.tests ψ f)
        (ω.comp (Reference.translate (site u.1 i))))).mass w
  rw [Omit.transformed_read ha hi]
  exact ha.tagged u e freq _ _

theorem actual (ha : Adapted f R ρ) (hi : Invariant ψ) (hrg : Arranged g)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hw : Sensor.Approaches (μ.map (fun ω => c.val • ω))
      (fun j => (Sensor.step Δ (Omit.channel ψ f R e freq g m z t))^[j] (reader h ψ freq)) W) :
    Almost (bits ρ) (μ.map (fun ω => c.val • ω)) W := by
  refine limit (Sphere.conformal_map hΔ c.val) (fun u =>
    Omit.transform_preserving hΔ (Equator.Rigid.cluster_orthogonal hν hS hμ) u c.val) ?_ hw
  exact fun j => (initial h ha hi freq).iterate Omit.interior
    (Omit.kernel ha hi hrg e freq m z t) Δ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
