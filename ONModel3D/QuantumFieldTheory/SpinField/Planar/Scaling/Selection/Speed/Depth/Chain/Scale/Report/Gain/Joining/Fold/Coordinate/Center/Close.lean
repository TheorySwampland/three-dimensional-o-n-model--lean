module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Physical

/-! Center the physical word readings and close the finite translation induction for all homogeneous orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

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

open Meet.Weight (actual)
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



open MeasureTheory NonGaussian Critical
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (ValidStep)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η c C δ : ℝ}
    {r : Row (Test.tests A) X} {u₁ : Route A (Word A m₀)}

local notation "P" => Test.sample _ (Reading.positive h.floor h.lower)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem close (ha : Ray.Aligned g (layers Z) b D e (Jet.row R₀ F))
    (hw : Horizon.Wide g l w J a R₀ S)
    (hr : Compare.Response l (actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t₀ R)
    (hm : ∀ᶠ s in g, q s (R₀ s) = layers Z s 0)
    (hF : Jet.Series g R₀ β hc hκ hq hh D hN hs u₀ sol r₀ Y F)
    (hn : ∀ k, Native g hκ hq R₀ Y F k)
    (hg : Integrability.Reliable g Z (Jet.row R₀ F))
    (hA : Selection.Layer.Word.Approach l (actual w J) t₀ Q (r.forward (D.pull K))
      (r.posterior (P).law) P (P).law)
    (hhZ : ∀ i, Homogeneous (Z i))
    (hν : IsFreeBoundaryState betaChi ν)
    (hwide : Exterior.Wide ν η c C) (hc₀ : 0 < c) (hC : 0 < C) (hδ : δ ≤ η)
    (hv : ∀ᶠ i in g, ValidStep ν hc u₁ κ' δ (Z i) (Z (i+1)))
    (hs' : Lattice.Samples l a (actual w J) ((Test.tests A).cylinders.words t₀ R)) :
    ∀ k, Lattice.Close l a (actual w J) ((Test.tests A).cylinders.words t₀ R) k := by
  let hp := fun s i => positive (h.source.floor s i) h.lower
  have hh' : ∀ s i, Homogeneous (layers Z s i) := fun _ _ => hhZ _
  have hcomp := Lattice.compatible (Test.tests A) t₀ R
  have hscreen := Shift.screened hp hwide hc₀ hC hδ hv hw.positive hw.common hw.sub
  have haz := Lattice.available hν hv hw.positive hw.common hw.sub
  have hd := Integrability.whole h hg ha hw.positive hw.common hw.sub hr hx hw.spatial hw.active hw.order
  have hP := Integrability.polynomialPanel h hg ha hw.positive hw.common hw.sub hr hx hw.spatial
    hw.active hw.order
  have hz := baseline hA hr
  refine Lattice.close hw.active hp hh' hz hcomp hP haz hs' ?_
  intro k h₀
  have hready := ready h ha hw hr hx hm hF hn hz hd k
  exact physical_omitted h hg ha hw.positive hw.common hw.sub hr hx hw.spatial hw.active
    hw.order hhZ hA k (Shift.paired hw.active hp hh' hcomp hscreen hready) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
