module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Private

/-! The clipped true posterior acts on a smaller input and the lifted channel average uses precisely its smaller ancestors. -/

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


variable (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)

abbrev tableAt (N : ℕ) := table p hp (box (combine N m))

abbrev channel (N : ℕ) := kernel (support hc N)

def background {s : ℕ} (y : ℕ → Pair A s) (m N : ℕ) :=
  Actual.Ancestor.Marginal.weight (fun j => (y j).1) (combine N m)

theorem projection_eq {s : ℕ} (y : ℕ → Pair A s) (h : n ≤ N) (g : Word A n → Direction) :
    reverseStep (tableAt (m := m) hp N) (channel hc N) (background y m N)
      (crop (h.trans (le_combine N m)) g) = projection hc hp y h g := by
  funext z
  simp only [projection,quotient,Actual.Ancestor.Marginal.Grade.mean,PowerSeries.smul_eq_C_mul]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem mean_lift [Nonempty A] (h : n ≤ N) (f : Test A n) :
    blockMean (channel hc N) (lift h f) =
      crop (combine_mono m h) (blockMean (channel hc n) f) := by
  have hs := Finset.Subset.trans (support hc n) (Critical.Cut.box_subset (combine_mono m h))
  exact funext fun x => congrArg PowerSeries.C (Actual.Ancestor.fine_read
    (support hc N) (Critical.Cut.box_subset h) hs x f)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem fine_lift [Nonempty A] (h : n ≤ N) (g : Word A (combine n m) → Direction) (f : Test A n) :
    fine (channel hc N) (crop (combine_mono m h) g) (lift h f) =
      crop (combine_mono m h) (fine (channel hc n) g f) := by
  unfold fine
  rw [mean_lift]
  rfl

include hp in
theorem fine_size {g : Word A (combine n m) → Direction} (hk : 0 < k)
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1) (hg : Envelope p d k D g) :
    Envelope p d k D (fine (channel hc n) g f) :=
  hg.right hp hk (f := fun x => (channel hc n x).mean f)
    (fun x => (channel hc n x).abs_mean_bound hf)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
