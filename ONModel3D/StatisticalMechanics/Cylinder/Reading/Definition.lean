module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Coordinate
public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Normal
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Combined

/-! The full finite collection of spin coordinates and its transverse reading.
The sine component has the positive Fourier sign, so translating a layer
by the inverse shift multiplies its complex coefficient by the positive phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

abbrev Pair (N : ℕ+) := SpinSpace N × SpinSpace N

abbrev Full (N : ℕ+) (S : Finset Label) := SpinSpace N × (↥S → Pair N × Pair N)

def cut (w : SpinSpace N) : Rotor.Field N := fun i => w i.val

def flatten (p : Pair N) : Mehler.Index N → ℝ := Sum.elim (cut p.1) (cut p.2)

def proj (z : Full N S) : Truncation.Space N S :=
  (cut z.1, fun k => (flatten (z.2 k).1, flatten (z.2 k).2))

/-- Per-site normalization in units of the infinite-cylinder standard deviation. -/
def scale (L : ℕ+) (A : ℝ) (k : Label) :=
  Real.sqrt L.val * Real.sqrt 2 / (L.val : ℝ)^2 / Real.sqrt (A / (2 * Shape.omega k.val))

def mode (A : ℝ) (k : Label) (v : Layer N L) : Pair N :=
  (scale L A k • ∑ p, (Fock.translation p k.val.val).re • (v p).val,
   scale L A k • ∑ p, (Fock.translation p k.val.val).im • (v p).val)

def delta (v : Layer N L) :=
  Real.sqrt L.val • ((Frame.normal v).val - (north N).val)

def Z (S : Finset Label) (A : ℝ) (p : Layer N L × Layer N L) : Full N S :=
  (delta p.2, fun k => (mode A k.val p.1, mode A k.val p.2))

def X (S : Finset Label) (A : ℝ) (p : Layer N L × Layer N L) : Truncation.Space N S :=
  proj (Z S A p)

theorem cut_delta (v : Layer N L) (i : Rotor.Axis N) :
    cut (delta v) i = Real.sqrt L.val * (Frame.normal v).val i.val := by
  simp [cut, delta, Direction.north_apply, i.property.ne']

theorem X_fst (S : Finset Label) (A : ℝ) (p : Layer N L × Layer N L) (i : Rotor.Axis N) :
    (X S A p).1 i = Real.sqrt L.val * (Frame.normal p.2).val i.val :=
  cut_delta p.2 i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
