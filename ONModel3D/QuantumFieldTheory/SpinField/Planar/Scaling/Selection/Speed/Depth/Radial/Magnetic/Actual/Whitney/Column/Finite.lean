module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Panel

/-! Telescope the uncentered variation to its finite posterior test at the cutoff radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Reverse (normAt)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}
    {F G : Layers A} {f g : Word A s → ℝ}

open Update.Field (increment increment_sum)
open Potential.Change (tail)

def finite (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V : Layers A) :=
  ∑ i ∈ range d, Potential.increment hc hq i H V

def value (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V : Layers A) (s : ℕ) :=
  ∑ i ∈ range d, Potential.mixed hc hq s i H V

theorem telescope (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V : Layers A) (s : ℕ) (z : Letters A) :
    (Hilbert.tests z).expand (box s) (partialWord (finite hc hq d H V) s) =
      (Hilbert.tests z).expand (box s) (value hc hq d H V s) := by
  rw [partial_expand,finite,value]
  simp only [Finset.sum_apply,← Meet.Correction.expand_apply,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Meet.Correction.expand_apply]
  exact increment_sum z _ s

theorem approximate (hδ : 0 < δ) (hk : 2 ≤ k)
    (hF : Decays z k δ D (finite hc hq d H V)) (ht : D * exp (-(δ*s)) ≤ ε) :
    NormLE z k ε (summed z (finite hc hq d H V) -
      (Hilbert.tests z).expand (box s) (value hc hq d H V s)) := by
  rw [← telescope]
  exact tail hδ hk hF ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
