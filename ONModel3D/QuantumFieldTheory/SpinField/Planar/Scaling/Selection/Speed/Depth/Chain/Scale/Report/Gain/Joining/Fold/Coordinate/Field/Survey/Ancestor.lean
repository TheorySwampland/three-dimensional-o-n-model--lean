module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Survey.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Lower.Physical

/-! Apply the same actual law, word expansion and sampled coordinates to the moving ancestor comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open PowerSeries WordJet
open Marginal
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N s : ℕ} {D : Detector A X} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

open Chain.Scale.Report (layers)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι]
    {l g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {S : ℕ → ℕ}
    {κ : ℝ} {p : ℕ → ℤ → Letters A} {u : Letters A}
    {b : Module.Basis ι ℝ X} {e : Letter.Pattern A → MvPowerSeries ι ℝ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}
    {d : ℕ} {K : Channel d A}
    (h : Linked l w m K u κ D p (layers Z))

local notation "Q" => Test.samples h.lower h.source.floor

variable {a : ℕ → ℝ}

open Recovery.Letter (Word)
variable {q : ℕ → ℕ → Letters A} {κ' : ℝ} {hκ : 0 < κ'}
    {hq : ∀ s j, Lower (q s j) κ'} {R₀ : ℕ → ℕ} {F : Jet.Laws A X S}

local notation "t₀" => Row.base Q (Row.rows w J (measured_rows (Jet.row R₀ F))) (D.pull K)


open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)

variable {m₀ : ℕ} {K₀ : Channel (width m₀) A}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K₀} {r₀ : ℝ}
    {hN : D.sites ⊆ box N} {u₀ : ∀ n, Sampling X (n+1)}
    {hh : ∀ s i, Homogeneous (q s i)} {hs : ∀ s, N ≤ S s}
    {sol : Jet.Solvers q S X} {Y : Jet.Fields X q}


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem ancestor (ha : Ray.Aligned g (layers Z) b D e (Jet.row R₀ F))
    (hw : Horizon.Wide g l w J a R₀ S)
    (hr : Compare.Response l (Meet.Weight.actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Meet.Weight.actual w J) t₀ R)
    (hm : ∀ᶠ s in g, q s (R₀ s) = layers Z s 0)
    (hF : Jet.Series g R₀ β hc hκ hq hh D hN hs u₀ sol r₀ Y F)
    (hn : ∀ k, Center.Native g hκ hq R₀ Y F k)
    (hz : BaseRow l (Meet.Weight.actual w J) (layers Z) ((Test.tests A).cylinders.words t₀ R))
    (hd : Integrability.Whole l a (Meet.Weight.actual w J) (layers Z) ((Test.tests A).cylinders.words t₀ R))
    (hsc : Shift.Screened l (Meet.Weight.actual w J) (layers Z) (fun s i => positive (h.source.floor s i) h.lower))
    (hhZ : ∀ i, Homogeneous (Z i)) :
    Word.Survey.Ancestor l a (Meet.Weight.actual w J) (layers Z)
      ((Test.tests A).cylinders.words t₀ R) := by
  exact assemble hF (Test.tests A) t₀ (fun s i => positive (h.source.floor s i) h.lower)
    hw hr.growth (middle hw.positive hw.common hw.sub hm hw.active) hz hd
    (Center.physical h ha hw hr hx hm hF hn hz hd hsc hhZ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey
end
