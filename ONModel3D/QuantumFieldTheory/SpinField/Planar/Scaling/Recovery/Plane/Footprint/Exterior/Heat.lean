module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Shift

/-! A closed isometric range containing every strictly positive heat
translate also contains the regular projection at time zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Heat

open Filter Set
open Scaling.Equator.Loop.Time.Light.Ultra
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Flow E) (V : Ultrafilter ι) (J : H →ₗᵢ[ℂ] D.regular V) (η : Space V E)

private theorem tendsto_heat_time :
    Tendsto (fun s : ℝ => (s:ℂ)*Complex.I) (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun s : ℝ => (s:ℂ)*Complex.I) 0 := by fun_prop
    simpa only [Complex.ofReal_zero, zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using (show (0:ℝ) < s from hs).le

theorem project_mem
    (hheat : ∀ s : ℝ, 0 < s → D.evolution V ((s:ℂ)*Complex.I) η ∈
      LinearMap.range (((D.regular V).subtypeₗᵢ.comp J).toLinearMap)) :
    (D.regular V).orthogonalProjectionOnto η ∈ LinearMap.range J.toLinearMap := by
  let y := (D.regular V).orthogonalProjectionOnto η
  let L := (D.regular V).subtypeₗᵢ.comp J
  have hc : IsClosed (LinearMap.range L.toLinearMap : Set (Space V E)) :=
    L.isometry.isClosedEmbedding.isClosed_range
  have hcont : ContinuousOn (fun z => D.evolution V z y.val) {z : ℂ | 0 ≤ z.im} :=
    D.regular_stable V y.property
  have hlim : Tendsto (fun s : ℝ => D.evolution V ((s:ℂ)*Complex.I) y.val)
      (𝓝[>] 0) (𝓝 y.val) := by
    have ht := (hcont 0 (by simp : (0:ℂ) ∈ {z : ℂ | 0 ≤ z.im})).tendsto.comp tendsto_heat_time
    change Tendsto ((fun z : ℂ => D.evolution V z y.val) ∘ fun s : ℝ =>
      (s:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 y.val)
    simpa only [Flow.evolution_zero, one_apply_eq_self] using ht
  have hy : y.val ∈ LinearMap.range L.toLinearMap := by
    refine hc.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsi : 0 < ((s:ℂ)*Complex.I).im := by simpa using (show (0:ℝ) < s from hs)
    change D.evolution V ((s:ℂ)*Complex.I) ((D.regular V).starProjection η) ∈ _
    rw [D.evolution_project V hsi]
    exact hheat s hs
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩

theorem project_eq
    (hheat : ∀ s : ℝ, 0 < s → D.evolution V ((s:ℂ)*Complex.I) η ∈
      LinearMap.range (((D.regular V).subtypeₗᵢ.comp J).toLinearMap))
    {h : H} (hpair : ∀ x : H, inner ℂ (J x).val η = inner ℂ x h) :
    (D.regular V).orthogonalProjectionOnto η = J h := by
  obtain ⟨y,hy⟩ := project_mem D V J η hheat
  change J y = _ at hy
  have he : y = h := by
    apply ext_inner_left ℂ
    intro x
    rw [← J.inner_map_map x y, hy, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hpair x
  rw [← hy, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Heat
