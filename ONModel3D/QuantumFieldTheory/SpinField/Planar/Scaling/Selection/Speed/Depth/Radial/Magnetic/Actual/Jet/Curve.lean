module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Answer

/-! Assemble the input to one homogeneous solve. Index n represents
degree n+1. The paired source contains only lower degrees, and is
formed with the same panel width at every time and degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference
open Meet.Reading (Hilbert positive)
open Chain.Scale.Report.Gain.Carrier (canon)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Update.Power (Pair update)
open scoped Classical

variable {A : Type} {m s n : ℕ}

def curve (v : ℕ → Pair A s) (n : ℕ) (t : ℝ) : Pair A s :=
  ∑ i : Fin n, t^(i.val+1) • v i.val

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)

abbrev Field (q : ℕ → Letters A) := ℕ → ∀ i, Hilbert (q i)
abbrev Law (A : Type) (s : ℕ) := ℕ → ℕ → Reverse.Row A s

def layers (Y : Field q) (n j : ℕ) : Layers A :=
  canon (positive (hq j) hκ) (Y n j)

def point (Y : Field q) (F : Law A s) (j n : ℕ) : Pair A s :=
  (layers hκ hq Y n j, F n (j+1))

def term (v : ℕ → Pair A s) (j n d : ℕ) :=
  Update.Power.extract ((n+1)^2) (n+1) (fun t =>
    update hc (positive (hq j) hκ) (positive (hq (j+1)) hκ) s (d+1) (curve v n t))

def source (Y : Field q) (F : Law A s) (n j : ℕ) : Pair A s :=
  ∑ d ∈ range n, term hc hκ hq (point hκ hq Y F j) j n d

theorem source_zero (Y : Field q) (F : Law A s) (j : ℕ) :
    source hc hκ hq Y F 0 j = 0 := by rw [source,range_zero,sum_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
