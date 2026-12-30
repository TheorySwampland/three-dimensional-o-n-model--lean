module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! Test the resampled kernel on nearby finite readouts and differentiate
at the limiting field reader. The signed symmetry and all strict
subcell estimates refer to this same kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Arranged Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Sensor (step Approaches)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] {ρ : Group3 →* Equiv.Perm A}
    {q r m n : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ t freq θ L H ξ : ℝ} {g : ↥(box n) → RealTest} {h : Tag.Fits ν ε f R e d}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hψ : Stair.Interior ψ)
    (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A)
    (hr : ∀ᶠ l in Meet.Restart.joint hν S p Q c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t l)
    (he : Lookup.Wall.Contract hν S (Q.map fun ω => c.val • ω) Δ ψ f e freq δ t g m θ D) :
    let π := Q.map fun ω => c.val • ω
    let K := Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
    ∀ P T, FiniteReadout (bits ρ) P → FiniteReadout (bits ρ) T →
      Near π (reader h ψ freq) δ P → Near π (reader h ψ freq) δ T →
      (∫ ω, Variation (signed (step Δ K P) (step Δ K T)) ω ^ 2 ∂π.toMeasure) ≤
        (∫ ω, Variation (signed P T) ω ^ 2 ∂π.toMeasure) * θ := by
  intro π K P T hP hT hn hn'
  exact Transfer.contract hν hS hp hQ hΔ hc hψ hr he hP.1 hT.1
    (ρ := ρ) hP.2 hT.2 hn.marker hn'.marker

variable [MeasurableSingletonClass A] {a : ℝ} {W : Reader (A × Tag.Bits)}
    {v : Letters (A × Tag.Bits)}

theorem calibrated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hψ : Stair.Interior ψ)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hD : Approximation (Normalize.table ↥(box n) t (Tag.channel e R freq)) L H ξ D)
    (hδ : 0 < δ)
    (hr : ∀ᶠ l in Meet.Restart.joint hν S p Q c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t l)
    (he : Lookup.Wall.Contract hν S (Q.map fun ω => c.val • ω) Δ ψ f e freq δ t g m (1/4) D)
    (hm : ∀ k, ∀ᶠ l in Meet.Restart.joint hν S p Q c, Tag.Match ν (min d (δ/2))
      (row h ψ freq g m ((width m:ℝ)^Δ) D l k)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) l)))
    (hw : Realizes (Q.map fun ω => c.val • ω) Δ
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) v W a)
    (hx : Approaches (Q.map fun ω => c.val • ω)
      (fun j => (step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D))^[j]
        (reader h ψ freq)) W) :
    let π := Q.map fun ω => c.val • ω
    let K := Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
    Letter.Packet.Field.Symmetry.Almost (bits ρ) π W ∧
      ∀ u, a ≤ u → u < 1/2 → Contraction π u (bits ρ) (G Δ K W) := by
  intro π K
  have hn : Near π (reader h ψ freq) δ W :=
    (close hν hS hp hQ hΔ hc hψ hm hx).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hW := actual ha hi hg hD hν hS hQ hΔ hx
  have ho := Thermal.Infrared.Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ) c.val
  have ht : Trial π Δ K (bits ρ) (reader h ψ freq) δ := by
    intro P T hP hT h₁ h₂
    have ht := comparison hν hS hp hQ hΔ hc hψ h ρ hr he P T hP hT h₁ h₂
    rw [mul_one_div] at ht
    exact ht
  exact ⟨hW,fun _ hu hu' => hw.contraction (Sphere.conformal_map hΔ c.val) ho
    hW (kernel ha hi hg hD _ _) (Letter.Packet.Field.Symmetry.Cell.of_erase rfl) ht hn hu hu'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
