module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Lower.Window

/-! Apply the lower coefficient comparison to the same physical trajectory as the measured word expansion. -/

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


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem physical (ha : Ray.Aligned g (layers Z) b D e (Jet.row R₀ F))
    (hw : Horizon.Wide g l w J a R₀ S)
    (hr : Compare.Response l (actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t₀ R)
    (hm : ∀ᶠ s in g, q s (R₀ s) = layers Z s 0)
    (hF : Jet.Series g R₀ β hc hκ hq hh D hN hs u₀ sol r₀ Y F)
    (hn : ∀ k, Native g hκ hq R₀ Y F k)
    (hz : BaseRow l (actual w J) (layers Z) ((Test.tests A).cylinders.words t₀ R))
    (hd : Integrability.Whole l a (actual w J) (layers Z) ((Test.tests A).cylinders.words t₀ R))
    (hsc : Shift.Screened l (actual w J) (layers Z) (fun s i => positive (h.source.floor s i) h.lower))
    (hhZ : ∀ i, Homogeneous (Z i)) :
    Small l a (actual w J) (layers Z) (fun s i => positive (h.source.floor s i) h.lower)
      ((Test.tests A).cylinders.words t₀ R) (Field.actual hκ hq R₀ Y u₀ R) := by
  refine recover hF _ hw hr.growth (middle hw.positive hw.common hw.sub hm hw.active)
    ?_ hn hz hd hsc (fun _ _ => hhZ _) (Lattice.compatible (Test.tests A) t₀ R)
  intro n B
  exact Coordinate.real h (hκ := hκ) (hq := hq) ha hw.positive hw.common hw.sub hr hx hm hw.active n B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
