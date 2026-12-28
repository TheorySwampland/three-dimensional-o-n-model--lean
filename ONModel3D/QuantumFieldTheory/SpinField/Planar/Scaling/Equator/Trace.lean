module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Cover

/-!
# Lattice trace test at the magnetic cluster set

The common spin contact cancels on each mesh. A compactly supported
solenoidal test detects the curl of the magnetic balance and its
truncated scalar primitive has a direct spin realization. For the
two required moments it suffices to approximate this scalar by
positive-distance spin correlations.

A sublinear cost over dyadic radii supplies low readings on every
orbit. The positive-axis spectral test is needed only on the
equality set. No field dimension or conformal law is an input.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical NonGaussian Orbit Filter
open Collision (State)
open scoped Topology

/-- Use one family of local shear stencils for the two magnetic
motions and for the reflected trace, with a diagonal choice of the
trace cutoff. -/
def experiment (ν : State) (T : ℕ → ℕ → Stencil)
    (contact : ℕ → ℕ → ℝ) (cutoff length : ℕ → ℕ) : Experiment ν where
  sensor s j := (T s j).toSensor
  contact := contact
  mirror j := (T (cutoff j) j).mirror ν (length j)

/-- A criterion on the actual XY spin observables, the angular
potential and the spectrum on its equality orbits. -/
theorem measured_of_cost {ν : State} {S : LatticeFamily} {p : RealTest}
    {m δ A : FieldLaw 2 → ℝ} {B : ℕ → ℝ} {e : Experiment ν}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : e.Covers S p)
    (hr : ∀ (k : ℕ → ℕ) (Q : FieldLaw 2), Tendsto k atTop atTop →
      Tendsto (sample ν S p ∘ k) atTop (𝓝 Q) →
      Tendsto (Mirror.reading e.mirror ∘ k) atTop (𝓝 (A Q)))
    (hc : ∀ L : ℕ, ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range L, Mirror.reading e.mirror (multiple (2 ^ i - 1) n) ≤ B L)
    (hb : Tendsto (fun L => B L / L) atTop (𝓝 0))
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (ha : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.AxisSpectrum (fun u => A (timeAct p u P))))
    (hm : ∃ q : ℝ, ∀ P ∈ clusterLaws ν S p, m P = q) :
    Rigid.Measured ν S p :=
  (Experiment.tracks hν hr).measured_of_constant (hw.tests hν) (Experiment.sparse hν hc hb)
    hν hS hp hi ha hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
