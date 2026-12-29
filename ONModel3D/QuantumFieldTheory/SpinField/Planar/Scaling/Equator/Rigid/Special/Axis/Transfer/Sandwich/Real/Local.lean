module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Locate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Physical

/-! The time average of a clipped local letter belongs to the actual past-cone algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (Hilbert localNet time)
open Margin (clock_intertwines wedgeCoordinates)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}

theorem local_pulse
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    {G : Ground (Hilbert hν hv (ht.mono_left hu))}
    {T₀ : Translation (Hilbert hν hv (ht.mono_left hu))}
    (hT : T₀.Covariant G.net.alg)
    (htime : ∀ s : ℝ, T₀.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet G.net (Metric.ball y r))
    {b : Letter} (hb : b.Local) {c : ℝ} (hc : 0 < c) :
    ∃ B ∈ G.net.alg (wedgeCoordinates '' Transfer.past 1), IsSelfAdjoint B ∧
      ∀ x, B (j r hν hS ha hl hn hu hv ht he x) =
        j r hν hS ha hl hn hu hv ht he (T.pulse (physical_clock r hν hS ha hl hn hu hv ht he) b hc x) := by
  rw [Letter.Local] at hb
  obtain ⟨d,e,y,R,hR,hinside,hrect,hdev⟩ := hb
  have hchart := Transfer.chartInside b.level b.point.2 d e hinside
  obtain ⟨A,hA,hself,hact⟩ := clipped_slab_color r hν hS ha hl hn hu hv ht he hp hQ hm hq h₂ hy hd
    b.color b.plane_smooth b.plane_compact (T.limit b.color b.level b.point.2)
    (T.measurable b.color b.level b.point.2) (T.real b.color b.level b.point.2) hc hchart
  let H := time_clock hν hv (ht.mono_left hu)
  let H₀ := physical_clock r hν hS ha hl hn hu hv ht he
  let O := wedgeCoordinates '' Transfer.past 1
  have hregion (s : ℝ) (hs : s ∈ tsupport b.temporal) :
      time hν hv (ht.mono_left hu) (s:ℂ) * A * time hν hv (ht.mono_left hu) (-(s:ℂ)) ∈ G.net.alg O := by
    have hle := (Light.Plane.localNet_mono hν hv (ht.mono_left hu) hrect).trans (hball y R hR)
    rw [planeNet_open _ Metric.isOpen_ball] at hle
    have hm' := (hT (ofSpaceTime s 0 0) O A).mp ((G.net.mono (hdev s hs)) (hle hA))
    have hneg : -ofSpaceTime s 0 0 = ofSpaceTime (-s) 0 0 := by simp [ofSpaceTime]
    rw [Translation.act,htime s,hneg,htime (-s),Complex.ofReal_neg] at hm'
    exact hm'
  refine ⟨average H b.temporal_smooth.continuous b.temporal_compact A,
    average_mem H _ _ A hregion,average_self H _ _ hself,?_⟩
  intro x
  exact (average_move H₀ b.temporal_smooth.continuous b.temporal_compact H (T.op b hc) A
    (j r hν hS ha hl hn hu hv ht he)
    (fun s x' => clock_intertwines r hν hS ha hl hn hu hv ht he (w := (s:ℂ)) (by simp) x')
    (fun x' => (hact x').symm) x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
