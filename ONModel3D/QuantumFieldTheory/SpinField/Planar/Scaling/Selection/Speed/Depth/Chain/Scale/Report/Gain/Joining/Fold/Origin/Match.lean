module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Bank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Inserted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Basis

/-! Use the same stationary coordinates for every measured direction and every row of the folded column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference NonGaussian Filter
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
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

variable {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {G : F.Solvable ι N z.rank o V} (data : G.PeriodData)

include hL hp hQ h he W hW hα

theorem measured (hf : Flow.Fit F) (hm : F.period = (width m:ℝ))
    (hs : Rank.Spans 0 W z.neutral G data) (hl : l ≤ g) :
    ∃ axis : Modes v ≃L[ℝ] (Fin z.rank → ℝ), ∀ y i,
      Tendsto (fun t : ℕ × ℕ => PowerSeries.coeff 0
        (Lag.outer G (Lag.inserted d a.R U (Seed.mark v)) 0 t.1 t.2 0 y i)) (atTop.curry l)
        (𝓝 (data.column (axis y) i)) := by
  obtain ⟨E,hE⟩ := hs
  refine ⟨(B).toBasis.equivFunL.trans E,fun y i => ?_⟩
  have ht := folded h he W hW hα z.neutral 0 hf hm ((B).toBasis.equivFunL y)
    (projection z hν hL hp hQ P _) (E := Lag.inserted d a.R U (Seed.mark v))
    (l := l) (y := y)
    (fun j t hp' => inserted a hL hp hQ d (Seed.mark v) hl j t hp' y) G i
  rw [hE] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
