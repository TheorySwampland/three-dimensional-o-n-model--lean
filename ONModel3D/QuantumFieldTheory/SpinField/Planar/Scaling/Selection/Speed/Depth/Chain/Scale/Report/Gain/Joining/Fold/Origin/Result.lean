module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Physical

/-! The measured template has a nondegenerate zeroth column without a separate spanning assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference NonGaussian Filter
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes Template)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Actual Network Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m (A × Tag.Bits)} {ν : Collision.State}
    {β : ℝ} {hβ : 0 < β}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} [g.NeBot] {w J : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reader (A × Tag.Bits)} {src : Modes v → Reference.Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {n : ℕ} {Φ : Reference.Family v.K z.coordinates.detector φ sensor src
      (Trace.table z.setup.orthonormalBasis.toBasis c₀ Y₀)}
    {hT : Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c₀ Y₀}
    (a : C.Reading J n Φ hT) {L : LatticeFamily} {p : RealTest}
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → Modes v → Reverse.Row (A × Tag.Bits) (S s)}
    {P : Potential.Profile v g w Z z.coordinates.detector hβ r f S χ}
    (d : Potential.Directions P z.setup.orthonormalBasis)
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (he : 0 < entry v.system v.W 0 0)
    {α : ℝ} (W : Fields z.coordinates α) (hW : W.seed = Seed.physical v h he) (hα : Δ < α)
    {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

local notation "U" => C.words J a.R
local notation "B" => z.setup.orthonormalBasis

set_option maxHeartbeats 2700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Period.Magnetic
open Flow.Mark (gram)
open Flow.Slot (table)

variable [FiniteDimensional ℝ (low Q Δ 44)] {j : ℕ} {q : ℝ} {R : Spacing}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Template σ e u z.setup.orthonormalBasis R q (width m) j
      (averaged σ.system σ.orthogonal e c) (averaged σ.system σ.orthogonal e d₀))
    {D : Module.End (MvPowerSeries (Fin z.rank) ℝ) (κ → MvPowerSeries (Fin z.rank) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin z.rank) ℝ}

include hL hp hQ W hW hα

theorem result (hd : ∀ y, gram t.frame W.form (D y) = y)
    (hX : t.book.Printed W.form D t.frame X)
    (hbase : ∀ (η : Flow.Wide) i, MvPowerSeries.constantCoeff (Print.scaled t.frame X η.val i) =
      t.frame.slice (table t.result) η.width i) (hl : l ≤ g) :
    ∃ axis : Modes v ≃L[ℝ] (Fin z.rank → ℝ), ∀ y i,
      Tendsto (fun p : ℕ × ℕ => PowerSeries.coeff 0
        (Lag.outer t.result.solution (Lag.inserted d a.R U (Seed.mark v)) 0 p.1 p.2 0 y i))
        (atTop.curry l) (𝓝 (t.result.data.column (axis y) i)) := by
  have hc : W.seed.Cubic := hW.symm ▸ Short.Spin.physical_cubic v h he
  exact measured a hL hp hQ d h he W hW hα t.result.data t.result.valid.fit t.period
    (Rank.template W z.neutral t hd hX hbase hc) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
