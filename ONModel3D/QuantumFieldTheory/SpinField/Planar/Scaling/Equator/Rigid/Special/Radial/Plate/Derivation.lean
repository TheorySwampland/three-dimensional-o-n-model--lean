module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Response
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FunProp

/-! If a directional derivative has a continuous formula near
a configuration for a dense set of tests, it has the same
formula for every test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Filter Set Metric
open scoped Topology

variable {H E : Type*} [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → H → ℝ} {g : E × H → ℝ} {S : Set H} {z w : E}

theorem derivative_dense (hd : Dense S) (hf : ∀ y, Continuous (f y))
    (hg : ∀ x, ContinuousAt g (z,x))
    (h : ∀ᶠ y in 𝓝 z, ∀ x ∈ S, HasDerivAt (fun t : ℝ => f (y + t • w) x) (g (y,x)) 0)
    (x : H) : HasDerivAt (fun t : ℝ => f (z + t • w) x) (g (z,x)) 0 := by
  let l := 𝓝[S] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  let q (s : ℝ) := z + s • w
  let F (y : H) (s : ℝ) := f (q s) y
  let G (y : H) (s : ℝ) := g (q s,y)
  have hq : Tendsto q (𝓝 0) (𝓝 z) := by
    simpa only [q,zero_smul,add_zero] using (show Continuous q by unfold q; fun_prop).tendsto 0
  have hp : Tendsto Prod.fst (l ×ˢ 𝓝 (0:ℝ)) (𝓝 x) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hq' : Tendsto (fun p : H × ℝ => q p.2) (l ×ˢ 𝓝 (0:ℝ)) (𝓝 z) :=
    hq.comp tendsto_snd
  have hu : TendstoUniformlyOnFilter G (G x) l (𝓝 0) := by
    refine Metric.tendstoUniformlyOnFilter_iff.mpr fun ε he => ?_
    have h₁ := (hg x).tendsto.comp (hq'.prodMk_nhds (tendsto_const_nhds (x := x)))
    have h₂ := (hg x).tendsto.comp (hq'.prodMk_nhds hp)
    exact (h₁.dist h₂).eventually_lt_const (by rw [dist_self]; exact he)
  have hh : ∀ᶠ p : H × ℝ in l ×ˢ 𝓝 (0:ℝ), HasDerivAt (F p.1) (G p.1 p.2) p.2 := by
    have hs : ∀ᶠ y in l, y ∈ S := self_mem_nhdsWithin
    filter_upwards [hs.prod_mk (hq.eventually h)] with p hp
    have hv := (hp.2 _ hp.1).scomp_of_eq p.2 ((hasDerivAt_id' p.2).sub_const p.2) (sub_self _).symm
    rw [one_smul] at hv
    refine hv.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [Function.comp_apply,F,q,sub_smul]
    congr 1
    abel
  have he := hasDerivAt_of_tendstoUniformlyOnFilter (g := F x) hu hh
    (.of_forall fun s => ((hf (q s)).tendsto x).mono_left nhdsWithin_le_nhds)
  simpa only [F,G,q,zero_smul,add_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
