module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Shift

/-! As the heat gap closes, evolution on the whole-plane ultraproduct
converges strongly to the pullback of the regular-space projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Complex (I)
open scoped Topology ComplexInnerProductSpace

private theorem evolution_heat_limit {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (D : Light.Ultra.Flow E) (V : Ultrafilter ι)
    (x : Light.Ultra.Space V E) :
    Tendsto (fun s : ℝ => D.evolution V ((s:ℂ)*I) x) (𝓝[>] 0)
      (𝓝 ((D.regular V).starProjection x)) := by
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  have hparam : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun s : ℝ => (s:ℂ)*I) := Complex.continuous_ofReal.mul continuous_const
      simpa only [Complex.ofReal_zero,zero_mul] using
        (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · exact hpos.mono (fun s hs => by simpa using hs.le)
  let y := (D.regular V).starProjection x
  have hy : y ∈ D.regular V := ((D.regular V).orthogonalProjectionOnto x).property
  have hc : ContinuousOn (fun z => D.evolution V z y) {z : ℂ | 0 ≤ z.im} :=
    D.regular_stable V hy
  have ht := ((hc 0 (show (0:ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)).tendsto.comp hparam)
  have ht' : Tendsto (fun s : ℝ => D.evolution V ((s:ℂ)*I) y) (𝓝[>] 0) (𝓝 y) := by
    simpa only [Function.comp_def,Light.Ultra.Flow.evolution_zero,one_apply_eq_self] using ht
  refine ht'.congr' ?_
  exact hpos.mono fun s hs => D.evolution_project V (by simpa using hs) x

private theorem adjoint_embedding {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : H →ₗᵢ[ℂ] E) (x : H) :
    e.toContinuousLinearMap.adjoint (e x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact e.inner_map_map y x

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
  {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

def regular (t : ℕ → ℝ) : Ambient ν U →L[ℂ] Ambient ν U :=
  Light.Recover.pullback (Light.Plane.embed hν hv) ((Light.Plane.clock hν t).regular V).starProjection

theorem heat_limit {t : ℕ → ℝ} (ht : Tendsto t U atTop) (x : Ambient ν U) :
    Tendsto (fun s : ℝ => smooth hν U (Light.Plane.count t s) x) (𝓝[>] 0)
      (𝓝 (regular hν hv t x)) := by
  let e := Light.Plane.embed hν hv
  let D := Light.Plane.clock hν t
  have ht' := evolution_heat_limit D V (e x)
  have hp := e.toContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp ht'
  change Tendsto (fun s : ℝ => e.toContinuousLinearMap.adjoint (D.evolution V ((s:ℂ)*I) (e x)))
    (𝓝[>] 0) (𝓝 (regular hν hv t x)) at hp
  refine hp.congr' ?_
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  filter_upwards [hpos] with s hs
  have he : D.evolution V ((s:ℂ)*I) (e x) = e (smooth hν U (Light.Plane.count t s) x) :=
    Light.Plane.clock_embed hν hv ht hs x
  rw [he,adjoint_embedding]

theorem regular_inner (t : ℕ → ℝ) (x y : Ambient ν U) :
    ⟪x,regular hν hv t y⟫ = ⟪regular hν hv t x,y⟫ := by
  let e := Light.Plane.embed hν hv
  let P := ((Light.Plane.clock hν t).regular V).starProjection
  change ⟪x,e.toContinuousLinearMap.adjoint (P (e y))⟫ =
    ⟪e.toContinuousLinearMap.adjoint (P (e x)),y⟫
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
