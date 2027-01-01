module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Coefficient

/-! Any coefficient of the true tilted posterior has the common localization budget along the moving series. -/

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


variable [Nonempty A] {S : ℕ → ℕ} {Z : ℕ → Panel A X S}
    {hc : Meet.Mixing.Interior K}

theorem node (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (u s i) (v s i) η)
    (hp : ∀ s i S x, 0 < entries (u s i) S x) (hq : ∀ s i S x, 0 < entries (v s i) S x)
    (hk : 0 < k) (d : ℕ) (h : ∀ j < d, Tame l R u v (Z j)) :
    Uniform l R u v k (fun s x i => coefficient hc (hp s i) (fun j => Z j s x i) d) := by
  let B (j : ℕ) (t : ℝ) (s : ℕ) (x : X) (i : ℕ) :=
    rule hc (hp s i) (curve (fun a => Z a s x i) d t).1 j
  have hb (j : ℕ) (t : ℝ) : Uniform l R u v k (B j t) :=
    operation (Tame.curve h t) hr ht hp hq hk j
  have he := Uniform.sum (J := range (d+1))
    (F := fun j => extract (d^2) d (B j)) hk (fun j _ =>
      Uniform.sum (J := range (d^2+1))
        (F := fun a => Update.Power.weight (d^2) d a • B j a) hk
        (fun a _ => (hb j a).scale hk _))
  have ha : (∑ j ∈ range (d+1), extract (d^2) d (B j)) =
      fun s x i => coefficient hc (hp s i) (fun j => Z j s x i) d := by
    funext s x i
    simp only [extract,Finset.sum_apply,Pi.smul_apply,coefficient,B]
  rwa [ha] at he

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
