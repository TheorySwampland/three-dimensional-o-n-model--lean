module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Torus

/-! Physical periodic cylinders. Coordinate zero is time and the
transverse square has the same ordering as the transfer operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory PhaseDiagram

abbrev T (n : ℕ) (L : ℕ+) := ZMod n × ZMod L.val × ZMod L.val

abbrev law (N L : ℕ+) (β : ℝ) (n : ℕ) [NeZero n] :=
  (torusLaw N β (FixedCenter.Large.prismMap n L.val)).toMeasure

variable {N L : ℕ+} {n : ℕ}

def slice (j : ZMod n) (σ : T n L → Spin N) : Layer N L := fun x => σ (j,x 0,x 1)

def read (m : ℕ) (σ : T n L → Spin N) : Layer N L × Layer N L :=
  (slice 0 σ,slice m σ)

theorem continuous_slice (N L : ℕ+) (j : ZMod n) :
    Continuous (slice (N := N) (L := L) j) :=
  continuous_pi fun x => continuous_apply (j,x 0,x 1)

theorem continuous_read (N L : ℕ+) (n m : ℕ) :
    Continuous (read (N := N) (L := L) (n := n) m) :=
  (continuous_slice N L 0).prodMk (continuous_slice N L (m : ZMod n))

def priorDensity (β : ℝ) (m k : ℕ) (z : Layer N L × Layer N L) :=
  (Spectral.power N L β m z).re * (Spectral.power N L β k z).re /
    Spectral.partition N L β (m+k)

def stationaryDensity (β : ℝ) (m k : ℕ) (z : Layer N L × Layer N L) :=
  Stationary.P N L β m z.1 z.2 * Stationary.P N L β k z.1 z.2 /
    Spectral.theta N L β (Vacuum.lead N L β) (m+k)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
