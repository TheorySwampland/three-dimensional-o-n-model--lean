module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! Similarity covariance at each cluster and continuation of a local
inversion test to all separated magnetic configurations. Every test
uses the exponent of the same law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit
open FirstZero.Ball QFTInfra.Foundation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m : FieldLaw 2 → ℝ} {b : ℝ → ℝ} {t₀ : ℝ} {P : FieldLaw 2}
  {T : RealTest →ₗ[ℝ] RealTest} {V : Set (Point 2)}

namespace Global

theorem similar (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) : Similar (Magnetic.kernel P) (Law.dimension p P) := by
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hP
  exact FirstZero.Ball.similar hr hk (h.scales hν hS hp hP)

/-- It suffices to verify inversion of the real moments on one open
patch away from the pole. The patch can depend on the limiting law. -/
theorem conformal_of_local (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p)
    (ht : Acts (Law.dimension p P) T) (ho : IsOpen V) (hn : V.Nonempty) (hz : 0 ∉ V)
    (he : ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
      RealWord P l f = RealWord P l (T ∘ f)) :
    Conformal (Magnetic.kernel P) (Law.dimension p P) := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hP
  exact transport hr.1 hk ha ht ho hn hz he (h.similar hν hS hp hP)

/-- Only the differences between tests on the given realizing sequence
are needed. The two tests in each difference use identical spacings. -/
theorem conformal_of_mesh (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {a : ℕ → Spacing} (ha : Vanishing a)
    (hP : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 P))
    (ht : Acts (Law.dimension p P) T) (ho : IsOpen V) (hn : V.Nonempty) (hz : 0 ∉ V)
    (he : ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
      Tendsto (fun j => RealWord (law ν S (probeUnit ν S p) (a j)) l f -
        RealWord (law ν S (probeUnit ν S p) (a j)) l (T ∘ f)) atTop (𝓝 0)) :
    Conformal (Magnetic.kernel P) (Law.dimension p P) := by
  apply h.conformal_of_local hν hS hp ⟨a, ha, hP⟩ ht ho hn hz
  intro n l f hf
  have hl := Selection.probe_limit_of_tendsto hν hS hp ha hP
  have hu (g : Fin n → RealTest) :
      Tendsto (fun j => RealWord (law ν S (probeUnit ν S p) (a j)) l g) atTop
        (𝓝 (RealWord P l g)) := (hl.2 n (fun i => componentTest (l i) (g i))).2.2
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hu f).sub (hu (T ∘ f))) (he l f hf))

end Global

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
