module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Prepared.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.FromHeat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer

/-! # Density of positive-heat preparations -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Complex Ultra Recover
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
  (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
  (ht : Tendsto t U atTop)

/-- Preparations by positive heat and supported readings have dense linear span. -/
theorem prepared_total :
    (Submodule.span ℂ {x | Prepared hν hv ht x}).topologicalClosure = ⊤ := by
  let H := Hilbert hν hv ht
  let S := Submodule.span ℂ {x : H | Prepared hν hv ht x}
  let J := inject hν hv ht
  let D := clock hν t
  let K := S.topologicalClosure.map J.toLinearMap
  have hprep {x : H} (hx : Prepared hν hv ht x) : x ∈ S.topologicalClosure :=
    S.le_topologicalClosure (Submodule.subset_span hx)
  have hpreserve (F : H →L[ℂ] H)
      (hF : ∀ x : H, Prepared hν hv ht x → F x ∈ S.topologicalClosure) :
      ∀ x ∈ S.topologicalClosure, F x ∈ S.topologicalClosure := by
    intro x hx
    have hspan : S ≤ S.topologicalClosure.comap F.toLinearMap :=
      Submodule.span_le.mpr fun y hy => hF y hy
    exact S.topologicalClosure_minimal hspan
      (S.isClosed_topologicalClosure.preimage F.continuous) hx
  have hclosed : IsClosed (K : Set (D.regular V)) := by
    change IsClosed (J '' (S.topologicalClosure : Set H))
    exact J.isometry.isClosedEmbedding.isClosedMap _ S.isClosed_topologicalClosure
  have hground : ground hν hv ht ∈ K := by
    rw [← inject_origin hν hv ht]
    exact Submodule.mem_map_of_mem (hprep Prepared.vacuum)
  have hheat (s : ℝ) (hs : 0 < s) (z : D.regular V) (hz : z ∈ K) :
      D.dynamics V ((s : ℂ) * I) z ∈ K := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    have hs' : 0 ≤ ((s : ℂ) * I).im := by simpa using hs.le
    change (clock hν t).dynamics V ((s : ℂ) * I) (inject hν hv ht x) ∈ K
    rw [inject_time hν hv ht hs']
    exact Submodule.mem_map_of_mem
      (hpreserve (time hν hv ht ((s : ℂ) * I)) (fun _ hp => hprep (hp.delay hs)) x hx)
  have hline : Tendsto (fun s : ℝ => (s : ℂ) * I) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * I) 0 := by fun_prop
      simpa only [ofReal_zero, zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using (show (0 : ℝ) < s from hs).le
  have hlim (x : H) :
      Tendsto (fun s : ℝ => time hν hv ht ((s : ℂ) * I) x) (𝓝[>] 0) (𝓝 x) := by
    have hc := (time_continuous hν hv ht x 0 (by simp)).tendsto.comp hline
    change Tendsto ((fun z : ℂ => time hν hv ht z x) ∘ fun s : ℝ => (s : ℂ) * I) (𝓝[>] 0) (𝓝 x)
    simpa only [time_zero, one_apply_eq_self] using hc
  have hread (X : operators Wave.Layer) (hX : X ∈ readings V t) (z : D.regular V) (hz : z ∈ K) :
      D.compress V X z ∈ K := by
    obtain ⟨P, hP, hPX⟩ := hX
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    change (clock hν t).compress V X (inject hν hv ht x) ∈ K
    rw [inject_observe hν hv ht hP hPX]
    refine Submodule.mem_map_of_mem (hpreserve (observe hν hv ht X) ?_ x hx)
    intro y hy
    refine S.isClosed_topologicalClosure.mem_of_tendsto (hlim (observe hν hv ht X y)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hprep (hy.insert (show 0 < s from hs) hP hPX)
  have hmin : physical hν hv ht ≤ K := by
    refine Sector.minimal D V (ground hν hv ht) (readings V t) hclosed hground
      (fun u _ hx => Sector.dynamics_mem_of_heat D V (digits_atTop hv) K hclosed hheat
        (z := (u : ℂ)) (by simp) hx) hread ?_
    intro X hX x hx
    obtain ⟨P, hP, hPX⟩ := hX
    rw [← D.compress_adjoint V X (dagger X) (.of_forall fun _ => rfl)]
    exact hread (dagger X) ⟨P, hP, on_adjoint hPX⟩ x hx
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : J x ∈ K := hmin (inject_mem hν hv ht x)
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx
  exact (J.injective he) ▸ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
