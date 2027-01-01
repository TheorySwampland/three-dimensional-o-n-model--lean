module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Cost

/-! Substitute the translated expansion at the fixed detector
input, uniformly over all admissible moving tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z : ℕ → Letters A} (h : Linked l w m K u κ D p (Chain.Scale.Report.layers Z))


open Window
open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "α" => size D p (layers Z) w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


open Residual (unitScale)
open Translate (place)
local notation "τ" => StatisticalMechanics.move

variable {B : ℕ} {L M : ℕ → ℕ} {v : ℕ → Site} {f : ∀ s, Reverse.Test A (L s)}
    (i : Position l (size D p (layers Z) w m)) (hs : Sight l (size D p (layers Z) w m) B L M v f)

local notation "j" => fun s => move (i.val s) s
local notation "y" => fun s => gap D p (layers Z) s 0
local notation "gapᵢ" => fun s => gap D p (layers Z) s (i.val s)
local notation "U" => measured_rows G

local notation "loc" => Offset.Located (Offset.sections l w J)
  (fun k => Offset.length α (Offset.base k)) (fun k => Z (Offset.row k))
  (S := fun k => S (Offset.row k)) (fun k => G (Offset.row k))


set_option maxHeartbeats 1600000 in
theorem local_error (ha : Ray.Aligned g (layers Z) b D e G)
    (hf : Ray.Fits h G) (hd : Fixed l α D p (layers Z) G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hc : J ≤ fun s => (Integrability.cap S s:ℝ)) (hu : loc)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ i : Position l α, ∀ {B : ℕ} {L M : ℕ → ℕ} {v : ℕ → Site}
      {f : ∀ s, Reverse.Test A (L s)} (hs : Sight l α B L M v f),
    (fun s => evaluate (M s) (hs.view s) (h.change s (i.val s) - (jet R n y s (i.val s)).2))
      =O[l] fun s => α s^N := by
  have hn := Row.interior hw hJ hl h.positive h.length
  have he := ha.expansion h hw hJ hl hf
  filter_upwards [accurate h hn he hr,eventually_gt_atTop N] with n hs hN i B L M v f ht
  have hcol := column hx hr h.positive hn i
  have hdir := mild hr.growth h.positive i
  have hfun := Drift.cost h i ht ha hw hJ hl hc hu
  have hq := quote h i ht ha he hd hw hJ hl hc n
  have he' := substitute h.positive hdir hfun (direction_zero hr.zero i.val) (input h)
    (gap_input h i) (hs i) hN hq
  refine he'.congr' ?_ EventuallyEq.rfl
  filter_upwards [hcol,hn.inside h.positive i] with s hc hi
  rw [map_sub,at_layer hi hc M ht.view]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
