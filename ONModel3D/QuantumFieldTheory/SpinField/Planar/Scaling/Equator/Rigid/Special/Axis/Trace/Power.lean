module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Calibration

/-! At any supporting cluster law the physical plane clock and the
ordinary vacuum geometry determine the full magnetic two-point power.
No local realization of the higher magnetic words is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter MeasureTheory Critical Collision NonGaussian Margin
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time localNet origin)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular UniqueCFT.Cap
open scoped Topology

theorem power {ν : State} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {G : Ground (Hilbert hν hv (ht.mono_left hu))}
    {T : Translation (Hilbert hν hv (ht.mono_left hu))}
    {R : ℝ → Motion (Hilbert hν hv (ht.mono_left hu))}
    (hΩ : G.vacuum = origin hν hv (ht.mono_left hu))
    (hT : T.Covariant G.net.alg)
    (htime : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet G.net (Metric.ball y r))
    (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (O : Region), IsOpen O →
      conjugate (R θ) (G.net.alg O) = G.net.alg (UniqueCFT.Cap.rotate θ '' O))
    (hp : p ≠ 0) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q)) :
    (∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) ∧ Calibrated Q (q/2) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨σ,h⟩ := joint_energy hν hS hp hQ
  obtain ⟨J,hJ⟩ := physical hν hS ha hl hu hv ht he hp hq h₂ hy hd h hΩ hT htime hball
  have hline := Crossing.InNet.power K hD hP hY hV hR hν hS hp hQ h hJ hq hy hd
  exact ⟨hline,Transfer.calibrated_of_power hν hS hp hQ hy hline⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
