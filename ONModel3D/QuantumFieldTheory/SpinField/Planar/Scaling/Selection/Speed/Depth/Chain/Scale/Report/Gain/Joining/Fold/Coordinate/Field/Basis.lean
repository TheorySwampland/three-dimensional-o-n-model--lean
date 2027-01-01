module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale


/-! An outer coefficient supported at a single degree represents a scalar coordinate of the fixed sampling scheme. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

open Finset PowerSeries WordJet Marginal Reference
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Actual.Update (Layers)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i j k m n N : ℕ} (u : ∀ i, Sampling X (i+1)) (V : ℕ → X → Layers A)
    (R : FormalMultilinearSeries ℝ X X)

def spike (i : ℕ) (h : Fin (u i).n) : FormalMultilinearSeries ℝ X ℝ :=
  Pi.single (i+1) ((u i).restore (Pi.single h 1))

theorem spike_self (i : ℕ) (h : Fin (u i).n) (y : X) :
    spike u i h (i+1) (fun _ => y) = Jet.basis (u i) h y := by
  rw [spike,Pi.single_eq_same]
  rfl

theorem spike_other {i j : ℕ} (h : Fin (u i).n) (hj : j ≠ i) :
    spike u i h (j+1) = 0 := by
  rw [spike,Pi.single_eq_of_ne (by omega)]

def change (k : ℕ) (x : X) (j : ℕ) : Layers A :=
  ∑ i ∈ range k, ∑ h : Fin (u i).n,
    (spike u i h).comp R (j+1) (fun _ => x) • V i ((u i).point h)

theorem change_zero (x : X) (j : ℕ) : change u V R 0 x j = 0 := by
  rw [change,range_zero,sum_empty]

theorem sample [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    (hp : ∀ S x, 0 < entries p S x) {Y : X → Meet.Reading.Hilbert p}
    (h : Jet.Graded (i+1) Y) (x : X) :
    canon hp (Y x) =
      ∑ j : Fin (u i).n, Jet.basis (u i) j x • canon hp (Y ((u i).point j)) :=
  ((h.map (Jet.canonical hp)) (u i) x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
