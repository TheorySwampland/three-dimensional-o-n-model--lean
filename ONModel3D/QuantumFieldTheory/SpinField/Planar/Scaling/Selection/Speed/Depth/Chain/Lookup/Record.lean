module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Parameters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation

/-! A record of the fixed lattice report identifies the probe law
within the same prepared neighborhood. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Chain.Scale
open Chain.Scale.Nearby (identifies separates table columns)
open Critical Filter MeasureTheory NonGaussian Reference Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart (approach)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open Letter.Packet.Field (Model)
open UniqueCFT.Report (Law)
open scoped Classical Topology Chain.Scale.Nearby

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ρ : Group3 →* Equiv.Perm A} {q r m N : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {B H χ : ℝ}
    {U : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}

theorem record (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hD : Approximation (Normalize.table ↥(box N) t (Tag.channel e R freq)) B H χ U)
    (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hw : Measured ν S p) (hm : 0 < m)
    (hready : ∀ᶠ L in approach ν S p Q, Tag.Ready ν (1/2) 2 g m z t L)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hs : separates hν S p Q ψ e freq τ)
    (v : Model Q (dimension p Q) m (A × Tag.Bits))
    (hK : v.K = Lookup.channel ψ f g m z U)
    (hU : v.U.letter = bits ρ) (hinner : Letter.Packet.Field.Low.Inner v) (L : ℕ)
    {V : Type*} [NormedAddCommGroup V] {z' : ℕ → V} {o : V}
    (hcol : let q := letters hν S h ψ freq g m z t U L
      ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (z' ∘ a) atTop (𝓝 o) →
        ∀ B x, Tendsto (fun i => entries (q (a i)) B x) atTop (𝓝 (entries v.q B x))) :
    Cap.Identifies ν S p Q (Real.log (width L)) (Real.log (width m)) z' o := by
  have hmove : Tendsto (fun n => n + 1) (axis ν S p Q m L) (axis ν S p Q m L) := by
    simpa only [show move 1 = (fun n : ℕ => n + 1) from funext move_one] using
      fixed_move hν hS hp hQ (Meet.Restart.scales v.system.covariance)
        (log_width hm) (Real.log (width L)) 1
  obtain ⟨P, hP, hsep⟩ := hs
  refine identifies (v := letters hν S h ψ freq g m z t U L) (q := v.q)
    hν hS hp hm hmove (hP.and hready) hcol ?_
  intro μ hμ hμ'
  have hmargin : ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧
      Letter.Packet.Field.Margin (Lookup.channel ψ f g m z U) a := by
    rw [← hK]
    exact ⟨v.a, v.actual.room, v.actual.narrow, v.actual.margin⟩
  obtain ⟨c, v', hc, _, hU', hmark, hlim⟩ :=
    source_at u hD hp hμ hw hm (hμ'.mono fun _ h => h.2) ha hi hg hmargin
  exact ⟨v'.q, hlim L, hsep μ hμ (hμ'.mono fun _ h => h.1) c hc v v' hinner hmark
    (hU'.trans hU.symm)⟩

theorem weighted (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hD : Approximation (Normalize.table ↥(box N) t (Tag.channel e R freq)) B H χ U)
    (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hw : Measured ν S p) (hm : 0 < m)
    (hready : ∀ᶠ L in approach ν S p Q, Tag.Ready ν (1/2) 2 g m z t L)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hs : separates hν S p Q ψ e freq τ)
    (v : Model Q (dimension p Q) m (A × Tag.Bits))
    (hK : v.K = Lookup.channel ψ f g m z U)
    (hU : v.U.letter = bits ρ) (hinner : Letter.Packet.Field.Low.Inner v) (L : ℕ)
    (c : Letter.Pattern (A × Tag.Bits) → ℝ) (hc : ∀ x, 0 < c x) (hc' : ∀ x, c x ≤ 1) :
    let q := letters hν S h ψ freq g m z t U L
    Cap.Identifies ν S p Q (Real.log (width L)) (Real.log (width m))
      (fun n => table c hc hc' (q n)) (table c hc hc' v.q) :=
  record u hD hp hQ hw hm hready ha hi hg hs v hK hU hinner L
    (columns c hc hc' (letters hν S h ψ freq g m z t U L) v.q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
