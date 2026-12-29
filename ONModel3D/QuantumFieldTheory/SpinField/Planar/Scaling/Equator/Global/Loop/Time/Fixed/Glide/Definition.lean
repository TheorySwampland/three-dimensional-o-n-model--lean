module

public import UniqueCFT.Entropy.Loop.Fillet.Vertical
public import UniqueCFT.Entropy.Repair.Shoulder

/-! Two sweeps between rounded corners of distinct radii. The left ray
is horizontal and the final ray stays fixed throughout both motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Glide

open UniqueCFT.Entropy.Sweep.Shoulder (drop rise)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet (phase)

def fall (s c x : ℝ) := drop s (max 0 (x-c))

/-- The terminal ray of the rounded corner passes through zero. -/
def corner (s L x : ℝ) :=
  if x ≤ 0 then rise s L - fall s (-(s*sin L)) x else -x*tan L

def jointX (X L a : ℝ) := X*(sin a - sin L)
def jointY (X L a : ℝ) := X*(cos a - cos L)

/-- Height of the moving left piece at fixed left turn a. -/
def wing (r X L a x : ℝ) :=
  jointY X L a + rise r a - fall r (jointX X L a - r*sin a) x

/-- The parameter t is the right turn. The right arc and its terminal ray are fixed. -/
def track (r X L t x : ℝ) :=
  if x ≤ jointX X L (L-t) then wing r X L (L-t) x else corner X L x

def normal (s a x : ℝ) := phase s 0 a x

def radial (s L x : ℝ) :=
  (1 - cos (L - normal s L x)) / cos (normal s L x)

def speed (r X L t x : ℝ) :=
  let a := L-t
  let θ := normal r a (x - jointX X L a)
  (X-r) * sin (a-θ) / cos θ

end Glide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
