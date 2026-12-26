module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! A positive sampling window inside an annulus. At a fixed physical
scale first take the magnetic limit. The sampling weights are finite
probabilities, so uniform estimates pass through the averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point unit index)
open Replica.Free (Dose)

def spinUnit (z : UnitFn) (n : ℕ) := (z (Harmonic.Magnetic.mesh n)).val

theorem spinUnit_pos (z : UnitFn) (n : ℕ) : 0 < spinUnit z n := (z _).property

def link (ν : State) (z : UnitFn) (n : ℕ) (i j : Site) : ℝ :=
  spinUnit z n ^ 2 * twoPoint ν (i-j)

def reach (n : ℕ) (r : ℝ) := ⌊r / unit n⌋₊

def cube (n : ℕ) (x : Point 2) (r : ℝ) : Finset Site :=
  (box (reach n r)).map (Equiv.addLeft (index n x)).toEmbedding

def avg (n : ℕ) (x : Point 2) (r : ℝ) (F : Site → ℝ) : ℝ :=
  (∑ i ∈ cube n x r, F i) / (cube n x r).card

structure Zone where
  center : Point 2
  width : ℝ
  shape : Point 2 → ℝ

def Zone.sites (D : Zone) (n : ℕ) := cube n D.center D.width

def Zone.region (D : Zone) := Metric.closedBall D.center (2 * D.width)

def Zone.sum (D : Zone) (n : ℕ) (F : Site → ℝ) :=
  avg n D.center D.width (fun i => D.shape (point n i) * F i)

def Zone.dose (D : Zone) (z : UnitFn) (n : ℕ) (t : ℝ) : Dose :=
  ∑ i ∈ D.sites n, Finsupp.single i
    (t * spinUnit z n ^ 2 * D.shape (point n i) / (D.sites n).card)

def window (x : Point 2) (r : ℝ) : Zone := ⟨x,r,fun _ => 1⟩

def shell (Δ : ℝ) (x e : Point 2) (r : ℝ) : Zone :=
  ⟨x + r • e, r/16, fun y => (powerKernel Δ x y)⁻¹⟩

def factor (Δ r : ℝ) := r ^ (-2 * Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
