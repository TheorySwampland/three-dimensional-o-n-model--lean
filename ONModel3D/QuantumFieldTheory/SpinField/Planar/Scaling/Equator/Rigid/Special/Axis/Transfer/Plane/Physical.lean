module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Geometry.Wedge.Translation

/-! Physical time translation of a rectangle reading inside a developed disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set MeasureTheory
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time time_star time_origin localNet origin rectangle)
open NonGaussian (betaChi)
open UniqueCFT.Modular (localSpace selfAdjoint_mem realOrbit)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime shifted)
open UniqueCFT.Geometry.Pulse (develop)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Index} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {G : Ground (Hilbert hν hv ht)} {T : Translation (Hilbert hν hv ht)}

theorem local_disk (hΩ : G.vacuum = origin hν hv ht) (hT : T.Covariant G.net.alg)
    (he : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = time hν hv ht s)
    (hD : ∀ y : ℂ, ∀ r > 0, localNet hν hv ht (Metric.ball y r) ≤ planeNet G.net (Metric.ball y r))
    {s : ℝ} {O : Region} {x : Hilbert hν hv ht} {d e y : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : rectangle d e ⊆ Metric.ball y r)
    (hu : develop (Metric.ball y r) ⊆ shifted (ofSpaceTime s 0 0) O)
    (hx : x ∈ localSpace (localNet hν hv ht (rectangle d e)) (origin hν hv ht)) :
    time hν hv ht s x ∈ Vacuum.network G O := by
  have hle := (Equator.Loop.Time.Light.Plane.localNet_mono hν hv ht hb).trans (hD y r hr)
  rw [planeNet_open _ Metric.isOpen_ball] at hle
  have hregion := hle.trans (G.net.mono hu)
  have hneg : -ofSpaceTime s 0 0 = ofSpaceTime (-s) 0 0 := by simp [ofSpaceTime]
  have hstar : time hν hv ht (-s : ℝ) = star (time hν hv ht s) := by
    simpa only [Complex.conj_ofReal, Complex.ofReal_neg] using time_star hν hv ht
      (show 0 ≤ (s : ℂ).im by simp)
  have hfix : star (time hν hv ht s) G.vacuum = origin hν hv ht := by
    rw [← hstar, hΩ]
    exact time_origin hν hv ht (by simp)
  change x ∈ (time hν hv ht s) ⁻¹' (Vacuum.network G O : Set _)
  change x ∈ closure (realOrbit (localNet hν hv ht (rectangle d e)) (origin hν hv ht) : Set _) at hx
  refine closure_minimal ?_ ((Vacuum.network G O).isClosed.preimage (time hν hv ht s).continuous) hx
  rintro _ ⟨A, hA, ha, rfl⟩
  have hm := (hT (ofSpaceTime s 0 0) O A).mp (hregion hA)
  rw [Translation.act, he s, hneg, he (-s), hstar] at hm
  have ha' : IsSelfAdjoint (time hν hv ht s * A * star (time hν hv ht s)) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, ha.star_eq, mul_assoc]
  have hm' := selfAdjoint_mem hm ha' G.vacuum
  change time hν hv ht s (A (star (time hν hv ht s) G.vacuum)) ∈ localSpace (G.net.alg O) G.vacuum at hm'
  rwa [hfix] at hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
