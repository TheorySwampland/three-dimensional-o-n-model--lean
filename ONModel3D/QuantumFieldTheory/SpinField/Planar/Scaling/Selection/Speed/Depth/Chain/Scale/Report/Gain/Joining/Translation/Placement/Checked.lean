module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pixels

/-! All single-site tests through one finite depth are simultaneous stopping conditions on the same magnetic axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

open Joining.Experiment (Sample)
open Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable [Nonempty A] {Y : Reader (Word A m)} {H : Word A m → Law A}
    {P : Decoder Index A} {Δ : ℝ} {k N : ℕ} {Z : Finset Site}
    {q : Sequence (normalizedLaw Q) Y} {z : Site}

variable {h : ℕ} {B : Type} [Fintype B] {R : Reader B} {u : Decoder Index A}
    {d : Cell (normalizedLaw Q) R V} {j : ℕ → ℕ} {a : ℕ → Sample A m}
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)

open Experiment.Pixels (rawSites)

abbrev FineFamily (μ : FieldLaw 2) (a : Decoder Index A) (Δ : ℝ) (m : ℕ) :=
  ∀ h : ℕ, ∀ y : Site, Sequence μ (evaluation (view Δ m (h+2) y a) tests)

def FineTests (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (m L : ℕ) (Δ : ℝ) (d : Outer (normalizedLaw Q) R k N Z)
    (q : FineFamily (normalizedLaw Q) u Δ m) (l : ℕ) (ε : ℝ) (i : ℕ) : Prop :=
  ∀ h ∈ Finset.range l, ∀ z ∈ rawSites m (Z ∪ box N) h,
    ∀ hz : ancestor m (h+1) z ∈ Z, ∀ hn : ancestor m (h+1) z ∉ box N, ∀ v,
      Checked ν.toMeasure (sample hν S m L i) (shrink Δ m) (q h (child m z v))
        (fineCell (d _ hz hn) u Δ m (h+2) (child m z v)) (l-h) ε

omit [Nonempty A] in
theorem fine_schedule (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) [IsCountablyGenerated (Chain.axis ν S p Q m L)]
    (hΔ : Stress.ConformalLaw Q Δ) (d : Outer (normalizedLaw Q) R k N Z)
    (q : FineFamily (normalizedLaw Q) u Δ m) (l : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Chain.axis ν S p Q m L, FineTests hν S m L Δ d q l ε i := by
  unfold FineTests
  refine (eventually_all_finset _).mpr fun h _ => (eventually_all_finset _).mpr fun z _ => ?_
  refine eventually_all.mpr fun hz => eventually_all.mpr fun hn => eventually_all.mpr fun v => ?_
  have hh := schedule (L := L) hν hS hp hQ hc hm (continuous_shrink Δ m)
    (Experiment.Reading.preserving hΔ m) (q h (child m z v))
    (fun _ : Unit => fineCell (d _ hz hn) u Δ m (h+2) (child m z v)) (l-h) he
  exact hh.mono fun i hi => hi ()

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
