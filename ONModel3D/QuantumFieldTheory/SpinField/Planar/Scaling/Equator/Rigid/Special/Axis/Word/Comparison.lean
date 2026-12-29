module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Power

/-! The full reflected comparison on the same physical plane clock.
Only the real single-leg sector is needed to read the modular phase.
The two ordered word limits use the same truncations of the grid digit. -/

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

theorem comparison {ν : State} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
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
    (hp : p ≠ 0) (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} (hM : Reconstructs Q M W) :
    (∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) ∧
      Projection.Comparison W (q/2) (line Q 1) Projection.Inversion.region Projection.Inversion.region := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hn := (cluster_competes hν hS hp hQ).1
  obtain ⟨ρ,hρ,π,X,r⟩ := Recovery.Plane.exists_realization hS hl
  have hq' := zero_lt_one.trans hq
  obtain ⟨σ,h⟩ := joint_energy hν hS hp hQ
  obtain ⟨B⟩ := Probe.traces hν hS hp hQ hM.1 hq' h₂ hy hd
  obtain ⟨J,hJ,hm,hx⟩ :=
    B.physical r hν hS ha hl hn hu hv ht he hΩ hT htime hball hp hQ hq' h₂ hy hd h
  have hline := Crossing.InNet.power K hD hP hY hV hR hν hS hp hQ h hJ hq' hy hd
  have hΩ' (s : ℝ) : T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum := by
    rw [htime,hΩ]
    exact Equator.Loop.Time.Light.Plane.time_origin hν hv (ht.mono_left hu) (by simp)
  have hf (f : RealTest) (hf : Projection.Inside Projection.Inversion.future f) :=
    Angle.phase hν hS hp hQ hq' h₂ hy h hline K hD hP hY hV hR hJ hT hΩ' hm hf
  have hex :=
    B.word_exchange r hν hS ha hl hn hu hv ht he hΩ hT htime hball hp hQ hM hq h₂ hy hd hx hf
  exact ⟨hline,Probe.comparison_of_exchange hν hS hp hQ hM h hq' h₂ hy hline hex⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
