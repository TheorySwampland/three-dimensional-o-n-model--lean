module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Net
import Mathlib.Tactic.Positivity

/-! One set of good disk radii for all arm lengths and all moving labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

open UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.Pulse (planeNet)

/-- Measured and physical straight contacts share the same ultrafilter.
Only costs with a positive length on each side are used. -/
def Control (S : Finset Sweep.Site → ℝ) (Ω : H) (N : Net H)
    (t : ℕ → ℝ) (U : Ultrafilter ℕ) (s : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → ∀ e : ℝ → ℝ, ArmLimit S t U x e →
    ∀ u v : ℝ, 0 < u → 0 < v →
      netContact Ω (planeNet N) (exp s) (u*exp s) (v*exp s) ≤ e u + e v - e (u+v)

theorem Probes.control {N : Net H} (hp : Probes Ω (planeNet N) t U)
    (hν : IsFreeBoundaryState betaChi ν) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) :
    ∀ᵐ s, Control (entropy ν) Ω N t U s := by
  filter_upwards [hp.regular hΩ hm ht] with s hs
  intro x hx e he u v hu hv
  exact real_contact hν hU hx he hu hv hΩ hm (exhausts N Ω)
    (hp.detected hΩ hm ht hs hx hu hv)

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
