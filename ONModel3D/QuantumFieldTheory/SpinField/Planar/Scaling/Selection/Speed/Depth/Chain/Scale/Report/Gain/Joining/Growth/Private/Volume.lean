module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Singleton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Tilt

/-! Use the private marginal of the original finite spin experiment with
its one microscopic tilt, also for every later corrected layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

open MeasureTheory StatisticalMechanics NonGaussian
open Joining.Shield.Frontier (Sample Display)
open LayerBridge.Exterior (read)

structure Volume (ν : ProbabilityMeasure (SpinConfiguration 2)) (B U : Type) [Fintype B]
    [Fintype U] (m : ℕ) where
  region : Finset Site
  index : Type
  letter : index → Type
  [finiteIndex : Fintype index]
  [finiteLetter : ∀ i, Fintype (letter i)]
  [inhabited : ∀ i, Nonempty (letter i)]
  [measurable : ∀ i, MeasurableSpace (letter i)]
  [singleton : ∀ i, MeasurableSingletonClass (letter i)]
  book : Ordered index letter (Pattern 2 region)
  rows : ∀ i w, Measurable fun η => (book.kernel i η w).mass (w i)
  left : ℝ
  right : ℝ
  tilt : Joining.Shield.Raw.Tilt (Pattern 2 region × (∀ i, letter i)) left right
  start : ℕ
  known : ∀ η x y, Earlier book start x y → tilt.factor (η,x) = tilt.factor (η,y)
  input : (∀ i, letter i) → Site → Word B m
  prior : ∀ x y, Earlier book start x y → input x = input y
  atom : (∀ i, letter i) → Site → U
  level : ℕ → ℕ
  first : start ≤ level 0
  order : Monotone level
  observe : ℕ → (∀ i, letter i) → Site → B
  past : ∀ i x y, Earlier book (level i) x y → observe i x = observe i y
  rules : ℕ → Site → Word B m → Law B
  free : IsFreeBoundaryState betaChi ν

namespace Volume

attribute [instance] finiteIndex finiteLetter inhabited measurable singleton

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (a : Volume ν B U m)

abbrev State := ∀ i, a.letter i

def base := Joining.Shield.Raw.original ν (Joining.Shield.Raw.measurable_law a.rows)

instance base_prob : IsProbabilityMeasure a.base.law := (Joining.Shield.Raw.sample a.free a.rows).2

def weight := a.tilt.weight a.base

instance weight_prob : IsProbabilityMeasure a.weight.law := a.tilt.probability a.base

theorem sample : Sample ν (read a.region) a.book a.base.law := (Joining.Shield.Raw.sample a.free a.rows).1

theorem display : Display (a.base.law.tilted (fun x => Real.log (a.tilt.factor x)))
    Prod.snd (Joining.Shield.Raw.marginal a.weight) := by
  rw [← a.tilt.law a.base]
  exact Joining.Shield.Raw.display a.weight

theorem mixture : Mixture a.book a.start (Joining.Shield.Raw.marginal a.weight) :=
  mixture_tilt a.sample a.tilt.measurable a.tilt.upper
    (fun x => ⟨a.tilt.positive x,(a.tilt.bounds x).2⟩) a.known a.display

def experiment : Experiment B m where
  index := a.index
  localType := a.letter
  spin := Pattern 2 a.region
  book := a.book
  mass := Joining.Shield.Raw.marginal a.weight
  read := a.observe
  level := a.level
  order := a.order
  rules := a.rules
  initial f g hf hg he := a.mixture f g hf hg fun σ u hu => he σ u fun x y hxy =>
    hu x y fun j hj => hxy j (hj.trans_le a.first)
  past := a.past

def frame (J : Word B m → Law U) : Frame a.experiment (Word B m) U 0 where
  input := a.input
  atom := a.atom
  time := a.start
  kernel _ := J ∘ History.single
  initial := a.mixture
  past := a.prior

end Volume

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
