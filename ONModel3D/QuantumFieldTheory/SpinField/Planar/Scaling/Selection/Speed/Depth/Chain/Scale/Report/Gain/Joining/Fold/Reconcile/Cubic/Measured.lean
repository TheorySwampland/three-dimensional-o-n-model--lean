module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Physical
import Mathlib.Tactic.Linarith

/-! Read any permutation of a signed image of a ready word in the original physical panel. The normalizing pairs retain their fixed reference direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session} {t : a.Record} {z : t.Sheet} {q : z.Report}

local notation "Δ₀" => dimension p Q
local notation "m₀" => tri (L.a*k)
local notation "s₀" => Real.log (width 1)
local notation "ℓ₀" => Real.log (width m₀)
local notation "g₀" => Chain.axis ν S p Q m₀ 1
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ ((width m₀:ℝ)^Δ₀) x.t x.D 1
local notation "D₀" => Selection.Layer.displacement x.s.coordinates.detector (Chain.Scale.Report.layers Z₀)
local notation "w₀" => Radial.Measured.cost D₀ (Speed.cost a.G a.β s₀ ℓ₀) 1

open Fold
attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

variable [FiniteDimensional ℝ (Modes x.v)] {p₀ : t.Price} (e : q.Observation p₀)

local notation "word₀" => a.C.words a.J e.reading.R
local notation "n₀" => Meet.Weight.actual w₀ a.J'


open Reconcile
open Recovery.Letter.Restart.Symmetry (Group3)
open Radial.Magnetic.Word.Geometry (Ready scene)
open PowerSeries

local notation "p₁" => Profile.sample (Radial.Magnetic.Word.Survey.sample x.v p₀.G 4) word₀

theorem Sheet.Report.Observation.cubic_sample :
    ∃ D ≥ (1:ℝ), ∀ k : ℕ, ∀ᶠ s in g₀, ∀ j ≤ n₀ s,
      ∀ u : t.T.frame.Tone, Meet.Weight.start D (t.T.frame.size u) ≤ j →
      ∀ w, Ready p₀.α u j w → ∀ r : Group3, ∀ z,
      ((Contact.marks t.T.book u j w).map (Cubic.turnMark r)).Perm z →
      ∀ v, ∀ d ≤ k, coeff d (p₁ s j z v) =
        Cubic.factor r (scene u) w * coeff d (p₁ s j (Contact.marks t.T.book u j w) v) := by
  have hm := p₀.geometry 1 le_rfl
  have hh := mul_le_mul_of_nonneg_left hm.spread (Nat.cast_nonneg (α := ℝ) p₀.G)
  have hε : 16 ≤ (p₀.G:ℝ)*p₀.α := by linarith only [hh,hm.gap]
  obtain ⟨D,hD,h⟩ := Cubic.physical x.witness.action e.cubic_whole t.T.book
    t.T.period hm.short hm.margin.positive.le ((by decide : 0 < 8).trans_le hm.index) hε
  refine ⟨D,hD,fun k => ?_⟩
  filter_upwards [h k] with s hs j hj u ht w hw r z hz v d hd
  rw [← Cubic.perm (G := p₀.G) (U := word₀) (s := s) (j := j) x.witness.action hz,
    hs j hj u ht w hw r v d hd,Cubic.sign_marks r t.T.book hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
