module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Lift

/-! Localize the two posterior tests of the same inserted block against the same coarse observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000

open Meet.Green (discount discount_pos)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R : ℕ → ℕ}
    {u v : ℕ → ℕ → Letters A} {U W : ℕ → X → ℕ → Rule A}

open Actual.Jet (Tame Panel curve)
open Actual.Update.Power (Pair extract)
open Actual.Ancestor.Marginal (energySeries energy_zero)
open Actual.Ancestor.Marginal.Grade (path quotient response_expansion convolution)
open Meet.Taylor (table kernel response)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (C coeff)

open Actual.Ancestor (reverseStep blockMean BoundedJet)
open Actual.Ancestor.Insert (coarse fine)
open Actual.Ancestor.Marginal (weight)
open Update.Ring (combine_mono)
open Meet.Terminal (support)
open UniqueCFT.Report (Law)


variable [Nonempty A] {s t r : ℕ} {E B : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (y : ℕ → Pair A s)
    (hm : combine n m ≤ M) (hs : M ≤ N)

include hm hq in
theorem pair (hr : 0 < r) (ht : 0 < t)
    (h : ∀ g : Word A (combine n m) → Direction, Envelope p d t B g →
      Clip q d r D E hs (projection hc hp y (hm.trans hs) g))
    (f : Test A n) (hf : ∀ x, |f x| ≤ 1)
    (g : Word A (combine n m) → Direction) (hg : Envelope p d t B g) :
    let a := ((le_combine n m).trans hm).trans hs
    let G := crop (combine_mono m a) g
    Clip q d r D E hs (coarse (tableAt (m := m) hp N) (channel hc N)
      (background y m N) G (lift a f)) ∧
    Clip q d r D E hs (reverseStep (tableAt (m := m) hp N) (channel hc N)
      (background y m N) (fine (channel hc N) G (lift a f))) := by
  intro a G
  have ht' (g : Word A (combine n m) → Direction) (hg : Envelope p d t B g) :
      Clip q d r D E hs (reverseStep (tableAt (m := m) hp N) (channel hc N)
        (background y m N) (crop (combine_mono m a) g)) := by
    rw [projection_eq hc hp y (hm.trans hs)]
    exact h g hg
  constructor
  · exact (ht' g hg).multiply hq hr (f := lift ((le_combine n m).trans hm) f)
      (fun _ => hf _)
  unfold G
  rw [fine_lift]
  exact ht' _ (fine_size hc hp ht hf hg)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
