module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Geometry
import Mathlib.Tactic.Linarith

/-! The real clock and disk geometry determine every reconstructed word
and the magnetic primary at an axial supporting law. -/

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

open Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConformalFieldTheory.Ward (RealTime)

variable {ν : State} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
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
    (hp : p ≠ 0) (hlo : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))

include hν hS ha hl hu hv ht he hΩ hT htime hball K hD hP hY hV hR hp hlo hhi hy hd

theorem realTime {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hM : Reconstructs Q M W) :
    (∀ n l, RealTime (q/2) (W n l)) ∧ Scales Q (q/2) ∧ Equator.Law.dimension p Q = q/2 ∧
      (∀ t, Orbit.timeAct p t Q = Q) ∧ Conformal (Magnetic.kernel Q) (q/2) ∧
      Q ∈ primaryLaws ν S p := by
  obtain ⟨hline,hcmp⟩ :=
    comparison hν hS ha hl hu hv ht he hΩ hT htime hball K hD hP hY hV hR hp
      hlo (by linarith only [hhi]) hy hd hM
  exact Transfer.primary_of_power hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)
    hlo hhi hy hline hM hcmp Projection.Shift.region_nhds (Set.Subset.refl _)

theorem primary :
    Scales Q (q/2) ∧ Equator.Law.dimension p Q = q/2 ∧ (∀ t, Orbit.timeAct p t Q = Q) ∧
      Conformal (Magnetic.kernel Q) (q/2) ∧ Q ∈ primaryLaws ν S p := by
  obtain ⟨_,_,hM,_,_⟩ := Magnetic.reconstructs hν hS hp
    (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)
  exact (realTime hν hS ha hl hu hv ht he hΩ hT htime hball K hD hP hY hV hR hp
    hlo hhi hy hd hM).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
