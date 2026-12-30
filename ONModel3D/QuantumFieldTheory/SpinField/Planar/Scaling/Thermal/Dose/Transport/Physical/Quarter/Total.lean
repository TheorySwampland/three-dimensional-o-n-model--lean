module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Power
import UniqueCFT.Conformal.Modular.Inclusion.Strip
import UniqueCFT.Analysis.Modular.Core

/-! Quarter modular powers of the bounded disk vectors form a total family.
Their annihilator misses all Gaussian orbits along the middle line, hence
also on the real line. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter

open UniqueCFT.Modular
open Complex Filter Set
open scoped Topology InnerProductSpace Real

open UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Logarithm (power power_tendsto power_le power_analytic power_real smooth_top)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : StandardSubspace E} {x y u v : E}

theorem mid_tendsto {ι : Type*} {l : Filter ι} {f g : ι → E} (h : ∀ i, Graph D (f i) (g i))
    (hx : Graph D x y) (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => atMid D (f i)) l (𝓝 (atMid D x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => mid_dist (h i) hx)
    (tendsto_iff_dist_tendsto_zero.mp (hf.prodMk_nhds hg))

private theorem orbit_mid (D : StandardSubspace E) (u : E) (t : ℝ) :
    atMid D (Borchers.orbit D t u) = Borchers.orbit D (mid + t) u := by
  have hx := Borchers.orbit_graph D t u
  have hd := power_analytic hx
  have hg : Differentiable ℂ (fun z => Borchers.orbit D (z + t) u) :=
    (Borchers.orbit_differentiable D u).comp (differentiable_id.add_const _)
  refine strip_unique_interior hd.1 hd.2 hg.differentiableOn hg.continuous.continuousOn ?_ mid_inside
  intro s
  rw [power_real hx,add_comm,Borchers.orbit_add]

theorem mid_total (D : StandardSubspace E) {b : E}
    (h : ∀ x y, Graph D x y → ⟪b,atMid D x⟫_ℂ = 0) : b = 0 := by
  have hb : innerSL ℂ b = 0 := by
    refine Borchers.smooth_ext D fun u _ => ?_
    let f (z : ℂ) := ⟪b,Borchers.orbit D (mid - z) u⟫_ℂ
    have hf : Differentiable ℂ f := (innerSL ℂ _).differentiable.comp
      ((Borchers.orbit_differentiable D u).comp (differentiable_const _ |>.sub differentiable_id))
    have he (t : ℝ) : f t = 0 := by
      unfold f
      rw [sub_eq_add_neg,← Complex.ofReal_neg,← orbit_mid]
      exact h _ _ (Borchers.orbit_graph D (-t) u)
    have hz : f mid = 0 := strip_unique_interior hf.differentiableOn hf.continuous.continuousOn
      (differentiableOn_const 0) continuousOn_const he mid_inside
    unfold f at hz
    rw [sub_self,← Complex.ofReal_zero,Borchers.orbit_base,motion_zero] at hz
    exact hz
  exact inner_self_eq_zero.mp (show ⟪b,b⟫_ℂ = 0 from DFunLike.congr_fun hb b)

theorem mid_local_total {M : VonNeumannAlgebra E} {Ω b : E}
    (k : StandardAt M Ω) (h : ∀ A ∈ M, ⟪b,atMid (standard k.1 k.2) (A Ω)⟫_ℂ = 0) : b = 0 := by
  refine mid_total (standard k.1 k.2) fun x y hg => ?_
  obtain ⟨A,hA,hx,hy⟩ := graph_approx k.1 k.2 hg
  have hm := mid_tendsto (fun i => local_graph k.1 k.2 (hA i)) hg hx hy
  exact tendsto_nhds_unique (((innerSL ℂ b).continuous.tendsto _).comp hm)
    (tendsto_const_nhds.congr fun i => (h _ (hA i)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter
end
