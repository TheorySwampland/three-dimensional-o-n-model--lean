module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Rated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit

/-! Choose the short observation and its density on the normalized field. Summing the joint reading gives exactly the compensated table for each supported family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network Filter NonGaussian
open Eliminate (low Label averaged)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Equator.Rigid (normalizedKernel normalizedLaw Measured axialUnit Growth)
open Report.Gain.Joining.Calibration
open Report.Gain.Joining.Shield.Spectator
open Radial.Magnetic.Word
open High.Reprice (Transport)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {hν : IsFreeBoundaryState betaChi ν} (l : Layout hν S p s e u)
    {μ θ η : Flow.Wide} {a : ℝ} {r : ℕ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}

set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

local notation "ratio₀" => (((3 ^ l.a : ℕ) : ℝ))
local notation "unit₀" => l.first.frame.ends.unit
local notation "b₀" => l.jetBook unit₀
local notation "q₀" => (ratio₀ ^ (-(3 + 6 * l.δ)))

open Flow.Grade (law_agrees law_similar)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
variable [FiniteDimensional ℝ (low Q Δ 3)]
    {z : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ}
    {X : High.Supply κ Q Δ 3 z.exponent a η}
local notation "leftEnd" => Short.inner hν l.R unit₀ Δ (Flow.Mark.Book.left b₀)
local notation "rightEnd" => Short.outer hν l.R unit₀ Δ (Flow.Mark.Book.right b₀)
local notation "M₀" => Flow.reference (normalizedKernel Q) Δ X.k X.F.protect X.F.ratio.val

open Report.Gain.Joining.Acceleration.Support (Fiber)
open Report.Gain.Joining.Shield.Zoom (Signed Watches raw)
open Report.Gain.Joining.Shield.Frontier.Letter.Physical (indexDecidable stopDecidable)
open QFTInfra.Foundation (Point)
attribute [local instance 2000] indexDecidable stopDecidable

theorem Layout.signed_of_stage (hS : IsRawField S) (hp : p ≠ 0)
    {w : Stage hν e leftEnd rightEnd X.F l.R (3^l.a) M₀} {c : ℝ}
    (h : w.Priced X.m.a c) (ht : Clock ν S p Q w.clock)
    {A : Type} [Fintype A] [Nonempty A] {k : ℕ} {L : Report.Gain.Joining.Experiment.Layout k}
    {I : Finset L.Index} {P : Reference.Sensor (Field 2) A}
    (O : Finset ↥I → Set (Point 2)) (ho : ∀ J, Watches P (raw I J) (O J))
    (u₀ r₀ : ℝ) (V : Finset Site) :
    ∃ f : ∀ J : Finset ↥I, Fiber X.F u₀ r₀ V → (↥(raw I J) → A) → ℝ,
      Signed P (normalizedLaw Q) c f ∧ ∀ J x,
        (∑ i, f J x i) = Flow.value X.F.cost X.F.period_pos X.o η.width x.val ∧
          w.Reads hS (axialUnit hν) (O J) P (normalizedLaw Q) X.m.a x (f J x) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,ht.small,ht.laws⟩
  have hlim := Equator.Rigid.axialUnit_limit hν hS hp ht.small ht.laws (hg.unit hν hS hp hQ)
  obtain ⟨f,hf,hr⟩ := h.alphabet hS hlim.1 (Flow.reference_empty s.value_one rfl) O ho u₀ r₀ V
  refine ⟨f,hf,fun J x => ⟨?_,hr J x⟩⟩
  rw [(hr J x).total,X.stable η]
  rfl

variable {l}
theorem Layout.Spectators.quoted (h : l.Spectators) (hl : l.Projected)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : μ.val < θ.val)
    (hu : 1/3 ≤ a) (hu' : a < 1/2) (hη : η.val ≤ 1/10) :
    ∃ (r : ℕ) (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
      (z : Coating (c := l.c) (d := l.d) (l.first.template y).withPoint μ θ)
      (X : High.Supply κ Q Δ 3 z.exponent a η),
      Nonempty (Transport z.template.result.valid z.template.result.bound z.template.gain X) ∧
      X.F.cost = z.gain.a * l.first.frame.cost ∧
      X.N = {z.template.tuning with normal := z.template.result.normal, vacuum := z.template.result.vacuum} ∧
      1 ≤ X.F.cost ∧ ∃ (w : Stage hν e leftEnd rightEnd X.F l.R (3^l.a)
        (Flow.reference (normalizedKernel Q) Δ X.k X.F.protect X.F.ratio.val))
        (c : ℝ), 0 < c ∧ w.Priced X.m.a c ∧ Clock ν S p Q w.clock := by
  have := fixedEigen_finite s.system s.orthogonal 3
  let y' := stdOrthonormalBasis ℝ (fixedEigen s.system s.orthogonal 3)
  obtain ⟨z',hz⟩ := hl.coat_small y' hw
  obtain ⟨X',⟨J⟩,hcost,hN⟩ := z'.supplied_cost hu hu' hη
  exact ⟨_,y',z',X',⟨J⟩,hcost,hN,l.stage_of h hS hp J hcost hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
