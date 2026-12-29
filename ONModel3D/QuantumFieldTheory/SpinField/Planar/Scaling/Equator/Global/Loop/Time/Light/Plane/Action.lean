module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Hilbert

/-! # Action of bounded-region operators on the physical sector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

variable {P : Patch} {X : operators Wave.Layer}

theorem inject_pullback {T : (clock hν t).regular V →L[ℂ] (clock hν t).regular V}
    {x : Hilbert hν hv ht} (hx : T (inject hν hv ht x) ∈ physical hν hv ht) :
    T (inject hν hv ht x) = inject hν hv ht (pullback (inject hν hv ht) T x) := by
  obtain ⟨y,hy⟩ := inject_onto hν hv ht hx
  rw [← hy]
  apply congrArg (inject hν hv ht)
  apply ext_inner_left ℂ
  intro z
  rw [pullback_inner,← hy,LinearIsometry.inner_map_map]

theorem inject_observe (hP : Framed V t P) (hX : Wave.On V P X) (x : Hilbert hν hv ht) :
    (clock hν t).compress V X (inject hν hv ht x) =
      inject hν hv ht (observe hν hv ht X x) :=
  inject_pullback hν hv ht (compress_physical hν hv ht hP hX (inject_mem hν hv ht x))

theorem inject_star_observe (hP : Framed V t P) (hX : Wave.On V P X) (x : Hilbert hν hv ht) :
    star ((clock hν t).compress V X) (inject hν hv ht x) =
      inject hν hv ht (star (observe hν hv ht X) x) := by
  rw [observe,← pullback_star]
  exact inject_pullback hν hv ht (adjoint_physical hν hv ht hP hX (inject_mem hν hv ht x))

theorem observe_commute (hP : Framed V t P) (hX : Wave.On V P X) {Y : operators Wave.Layer}
    (h : Commute ((clock hν t).compress V X) ((clock hν t).compress V Y)) :
    Commute (observe hν hv ht X) (observe hν hv ht Y) :=
  pullback_commute (inject hν hv ht) h (inject_observe hν hv ht hP hX)
    (inject_star_observe hν hv ht hP hX)

theorem observe_inner (X : operators Wave.Layer) (x y : Hilbert hν hv ht) :
    ⟪x,observe hν hv ht X y⟫_ℂ =
      ⟪realize hν hv ht x,operator V X (realize hν hv ht y)⟫_ℂ := by
  rw [← realize_observe,pullback_inner]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
