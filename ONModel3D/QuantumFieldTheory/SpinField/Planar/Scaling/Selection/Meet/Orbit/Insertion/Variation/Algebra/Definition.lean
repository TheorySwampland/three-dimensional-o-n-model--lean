module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion

/-! A connected pair reading subtracts the convolution of its two
single readings at the same coefficient. Each lattice uses its own
posterior and observation set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (potential_moderate)

variable [DecidableEq ι] {f g : ℕ → regular hk} {u : regular hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

def covariance (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) (f g : regular hk) (d : ι →₀ ℕ) :=
  T d (times f g) - convolve (fun a => T a f) (fun a => T a g) d

def evaluation (w : Density ι e) (S : Finset Site) (d : ι →₀ ℕ) :=
  MvPowerSeries.coeff d (w.posterior S)

def bracket (w : ℕ → Density ι e) (S : ℕ → Finset Site)
    (f g : ℕ → regular hk) (d : ι →₀ ℕ) (n : ℕ) :=
  covariance (evaluation (w n) (S n)) (f n) (g n) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
