module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Rigid

/-! Test functions with gradient supported on the annulus are
locally constant at every source point, including words with slots
on opposite sides of the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space magnify continuous_magnify magnify_injective)
open Stress.Geometry

variable {ι κ : Type} {G : ScalarStressKernel 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {n : ℕ}
    {a : Block} {A : Table ι} {B : Table κ}

theorem partial_support (g : RealTest) (i : Fin 3) :
    tsupport ⇑(wardPartial ℝ i g) ⊆ tsupport ⇑g := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra h
  apply Function.mem_support.mp hz
  rw [wardPartial_apply, fderiv_of_notMem_tsupport ℝ h]
  rfl

theorem ring_stationary (g : RealTest)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ Table.ringRegion)
    (hx : x ∉ Table.ringRegion) : ∀ᶠ z in 𝓝 x, g z = g x := by
  have hd (i : Fin 3) : ∀ᶠ z in 𝓝 x, wardPartial ℝ i g z = 0 := by
    have hn : x ∉ tsupport ⇑(wardPartial ℝ i g) := fun h => hx (hcut i h)
    filter_upwards [(isClosed_tsupport ⇑(wardPartial ℝ i g)).isOpen_compl.mem_nhds hn] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hv : ∀ᶠ z in 𝓝 x, fderiv ℝ g z = 0 := by
    filter_upwards [eventually_all.mpr hd] with z hz
    refine ContinuousLinearMap.ext fun u => ?_
    have he : u = ∑ i, u i • axis i := by
      funext j
      simp [Finset.sum_apply, axis, Pi.single_apply]
    rw [he, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, show fderiv ℝ g z (axis i) = 0 from
      (wardPartial_apply i g z).symm.trans (hz i), smul_zero]
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hv
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball x ε).isPreconnected g.differentiable.differentiableOn
    (fun _ hz => he hz) hy (Metric.mem_ball_self hε)

theorem Block.OnRing.off (ha : a.OnRing) {y : Config 2 a.n} (hy : y ∈ a.region) (i : Fin a.n) :
    y i ∉ Table.ringRegion := by
  intro h
  have he := ha.far y hy (y i) h i
  norm_num [magnify, radius] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
