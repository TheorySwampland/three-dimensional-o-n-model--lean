module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Coordinate

/-! Use the pinned detector at the true central time. Every coefficient of every tested cylinder agrees with that of the same local measured law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    {C : Calibration hν ε δ M st l w Z hκ r f}
    [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Magnetic.Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Magnetic.Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "d₀" => Selection.Layer.displacement D₀ (layers Z)
local notation "U₀" => C.words J a.R

open Potential.Exact (profile)
open Lag.Align (Through)

theorem pinned (k : ℕ) : ∀ᶠ t in l, SameLaw (profile C) U₀ t k := by
  have hw := C.axis.speed
  have hJ := a.window.common
  have ht := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).2
  filter_upwards [Lag.Align.central C.aligned hw hJ a.exact a.response k,
    Lag.Panel.active (p := profile C) a.exact a.response,ht.eventually_ge_atTop 1]
    with t hu hp ht Y b
  have he := hp 0 (Nat.zero_le _) ht Y b
  simp only [Nat.cast_zero,neg_zero,show move 0 t = t by simp [move]] at he
  let G := localTable (profile C) t 0 Y b 0
  change U₀ 0 Y b t = G.comp (Actual.Window.direction a.R (fun _ => 0) t) at he
  have ht' := (Through.refl k G).comp hu
  rw [FormalMultilinearSeries.comp_id] at ht'
  change Through k (U₀ 0 Y b t) G
  rw [he]
  exact ht'

theorem real_origin (t : ℕ) (Y : Finset Site) (b : ↥Y → A) :
    Selection.Path.origin (U₀ 0 Y b t) = entries (Z t) Y b := by
  have h := Survey.at_word a.approach a.response t 0 Y b
  simpa only [layers,show move 0 t = t by simp [move]] using! h

theorem active {N : ℕ → ℕ} (hn : ∀ᶠ t in l, N t ≤ actual w J t) :
    ∀ᶠ t in l, ∀ j : ℕ, j ≤ N t → 1 ≤ j →
      Lag.Panel.Same (Actual.Window.direction a.R (fun _ => -(j:ℤ)) t)
        U₀ (localTable (profile C) (move (-(j:ℤ)) t)) t j := by
  filter_upwards [Lag.Panel.active (p := profile C) a.exact a.response,hn] with t hs h j hj hl
  exact hs j (hj.trans h) (hl.trans (hj.trans h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
