module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Horizontal

/-! Subexponential prices for the individual terms evaluated
on the translated tests. -/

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

set_option maxHeartbeats 1700000 in
include h in
theorem cost (ha : Ray.Aligned g (layers Z) b D e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hc : J ≤ fun s => (Integrability.cap S s:ℝ)) (hd : loc) :
    Controlled l α (functional U j M hs.view) := by
  have hz : Ray.priced g Z G := by simpa only [layers,move,add_zero,Int.toNat_natCast] using ha.priced
  have hz' : Ray.priced (Offset.sections l w J) (fun k => Z (Offset.row k))
      (S := fun k => S (Offset.row k)) (fun k => G (Offset.row k)) := by
    intro k
    obtain ⟨m',a',C,hC,he⟩ := hz k
    exact ⟨m',a',C,hC,(Offset.sections_move hw hJ hl).eventually he⟩
  let z := fun s => Row.index w J s (i.val s)
  have he : ∀ᶠ s in l, z s = move (i.val s) s :=
    ((Row.interior hw hJ hl h.positive h.length).inside h.positive i).mono fun _ hi => ite_eq_left hi
  have hM : ∀ᶠ s in l, M s ≤ S (z s) := by
    filter_upwards [he,covered h i hs hw hJ hl hc] with s he ht
    rwa [he]
  intro k
  obtain ⟨d,hh⟩ := Offset.restore (directions X) hz' hd k
  have ht : ∀ᶠ s in l, Offset.Based (Z (z s)) 0 d B (Offset.length α s) (hs.view s) := by
    filter_upwards [hs.size,hs.site,hs.test] with s hsize hsite hf
    refine Or.inr ⟨_,hsize,_,hsite,hs.inside s,f s,⟨1,⟨one_pos,le_rfl⟩,?_,?_⟩,rfl⟩
    · simpa using hf
    simpa using Reverse.normAt_bound (Z (z s)) 1 zero_le_one hf
  have hh' := Offset.Bound.slow (F := U) (S := S) (z := Z)
    h.positive i.val (hh 0 k le_rfl) hs.large hM ht
  intro δ hδ
  refine (hh' _ hδ).congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with s he
  simp only [functional,observe,show Row.index w J s (i.val s) = _ from he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
