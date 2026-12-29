module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.FromHeat

/-! # The embedded whole plane inside the regular space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory Complex
open scoped Topology
open StatisticalMechanics UniqueCFT.Entropy Ultra Recover
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)

/-- The part of the embedded whole plane in the regular space of the clock. -/
def core (t : ℕ → ℝ) : Submodule ℂ ((clock hν t).regular V) :=
  (LinearMap.range (embed hν hv).toLinearMap).comap ((clock hν t).regular V).subtype

theorem core_closed (t : ℕ → ℝ) : IsClosed (core hν hv t : Set ((clock hν t).regular V)) := by
  change IsClosed (Subtype.val ⁻¹' Set.range (embed hν hv))
  exact (embed hν hv).isometry.isClosedEmbedding.isClosed_range.preimage continuous_subtypeVal

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

theorem core_ground : ground hν hv ht ∈ core hν hv t := by
  exact ⟨vector U (vacuum ν), embed_vacuum hν hv⟩

include ht in
theorem core_time {z : ℂ} (hz : 0 ≤ z.im) {x : (clock hν t).regular V}
    (hx : x ∈ core hν hv t) : (clock hν t).dynamics V z x ∈ core hν hv t := by
  refine Sector.dynamics_mem_of_heat (clock hν t) V (digits_atTop hv) (core hν hv t)
    (core_closed hν hv t) ?_ hz hx
  intro s hs y hy
  obtain ⟨v, hvy⟩ := (show y.val ∈ LinearMap.range (embed hν hv).toLinearMap from hy)
  have hsi : 0 ≤ ((s : ℂ) * I).im := by simpa using hs.le
  change ((clock hν t).dynamics V ((s : ℂ) * I) y).val ∈ LinearMap.range (embed hν hv).toLinearMap
  change embed hν hv v = y.val at hvy
  rw [(clock hν t).dynamics_apply V hsi, ← hvy, clock_embed hν hv ht hs]
  exact LinearMap.mem_range_self _ _

/-- If all supported readings preserve the embedded whole plane, their adjoints
also do, and the physical sector is contained in it. -/
theorem physical_le_core
    (hX : ∀ X ∈ readings V t, ∀ x ∈ core hν hv t, (clock hν t).compress V X x ∈ core hν hv t) :
    physical hν hv ht ≤ core hν hv t := by
  refine Sector.minimal _ _ _ _ (core_closed hν hv t) (core_ground hν hv ht)
    (fun u _ hx => core_time hν hv ht (z := (u : ℂ)) (by simp) hx) hX ?_
  intro X hread x hx
  obtain ⟨P, hP, hP'⟩ := hread
  rw [← (clock hν t).compress_adjoint V X (dagger X) (.of_forall fun _ => rfl)]
  exact hX (dagger X) ⟨P, hP, on_adjoint hP'⟩ x hx

/-- It suffices to test the ambient reading after strictly positive heat times. -/
theorem core_compress_of_heat (X : operators Wave.Layer) (x : (clock hν t).regular V)
    (hheat : ∀ s : ℝ, 0 < s →
      (clock hν t).evolution V ((s : ℂ) * I) (operator V X x.val) ∈
        LinearMap.range (embed hν hv).toLinearMap) :
    (clock hν t).compress V X x ∈ core hν hv t := by
  let D := clock hν t
  let y := D.compress V X x
  have hm (s : ℝ) (hs : 0 < s) : D.dynamics V ((s : ℂ) * I) y ∈ core hν hv t := by
    have hsi : 0 < ((s : ℂ) * I).im := by simpa using hs
    change (D.dynamics V ((s : ℂ) * I) y).val ∈ LinearMap.range (embed hν hv).toLinearMap
    rw [D.dynamics_apply V hsi.le]
    change D.evolution V ((s : ℂ) * I)
      ((D.regular V).starProjection (operator V X x.val)) ∈ LinearMap.range (embed hν hv).toLinearMap
    rw [D.evolution_project V hsi]
    exact hheat s hs
  have hline : Tendsto (fun s : ℝ => (s : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * I) 0 := by fun_prop
      simpa only [ofReal_zero, zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using (show (0 : ℝ) < s from hs).le
  have hlim : Tendsto (fun s : ℝ => D.dynamics V ((s : ℂ) * I) y) (𝓝[>] 0) (𝓝 y) := by
    have hc := (D.dynamics_continuous V y 0 (by simp)).tendsto.comp hline
    change Tendsto ((fun z : ℂ => D.dynamics V z y) ∘ fun s : ℝ => (s : ℂ) * I) (𝓝[>] 0) (𝓝 y)
    simpa only [Flow.dynamics_zero, one_apply_eq_self] using hc
  refine (core_closed hν hv t).mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using hm s hs

theorem physical_le_core_of_heat
    (hX : ∀ X ∈ readings V t, ∀ x ∈ core hν hv t, ∀ s : ℝ, 0 < s →
      (clock hν t).evolution V ((s : ℂ) * I) (operator V X x.val) ∈
        LinearMap.range (embed hν hv).toLinearMap) :
    physical hν hv ht ≤ core hν hv t :=
  physical_le_core hν hv ht fun X hread x hx => core_compress_of_heat hν hv X x (hX X hread x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
