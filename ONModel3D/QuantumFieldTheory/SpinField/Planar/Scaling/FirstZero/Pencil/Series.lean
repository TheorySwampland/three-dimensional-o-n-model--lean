module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Series.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! The common factorial bound gives locally uniform convergence of
finite partial sums. It also controls families with varying coefficients
as the two parameters approach any fixed point together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Filter Branch
open scoped Topology

private theorem partial_entire (c : Data) (S : Finset (ℕ × ℕ)) :
    Entire (fun p => ∑ n ∈ S, term c p n) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using entire_const 0
  | @insert n S hn ih =>
    simp only [Finset.sum_insert hn]
    exact (((entire_const (c n.1 n.2)).mul (entire_fst.pow n.1)).mul (entire_snd.pow n.2)).add ih

theorem Bound.entire {c : Data} {C : ℝ} (h : Bound c C) (hC : 0 ≤ C) :
    Entire (value c) := by
  refine Entire.of_tendsto (L := atTop) (partial_entire c) ?_
  refine tendstoLocallyUniformly_iff_filter.mpr fun p => ?_
  have hp : 𝓝 p ≤ 𝓟 {x | ‖x‖ ≤ ‖p‖ + 1} :=
    le_principal_iff.mpr (continuous_norm.continuousAt.eventually_le_const (lt_add_one ‖p‖))
  refine TendstoUniformlyOnFilter.mono_right ?_ hp
  rw [← tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  exact tendstoUniformlyOn_tsum (f := fun n x => term c x n)
    (summable_majorant hC (by positivity : 0 ≤ ‖p‖ + 1)) fun n _ hx => h.term_le hC hx n

theorem value_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {a : ι → Data} {c : Data} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ᶠ i in L, Bound (a i) C)
    (ht : ∀ j k, Tendsto (fun i => a i j k) L (𝓝 (c j k))) :
    TendstoLocallyUniformly (fun i => value (a i)) (value c) L := by
  have hc : Bound c C := fun j k =>
    le_of_tendsto (ht j k).norm (hb.mono fun _ hi => hi j k)
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun p => ?_
  have hi : Tendsto (Prod.fst : ι × (ℂ × ℂ) → ι) (L ×ˢ 𝓝 p) L := tendsto_fst
  have hx : Tendsto (Prod.snd : ι × (ℂ × ℂ) → ℂ × ℂ) (L ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
  have hsum := tendsto_tsum_of_dominated_convergence (𝓕 := L ×ˢ 𝓝 p)
    (f := fun q n => term (a q.1) q.2 n) (g := term c p)
    (summable_majorant hC (by positivity : 0 ≤ ‖p‖ + 1))
    (fun n => (((ht n.1 n.2).comp hi).mul (hx.fst_nhds.pow n.1)).mul (hx.snd_nhds.pow n.2))
    (((hi.eventually hb).and (hx.norm.eventually_le_const (lt_add_one _))).mono
      fun _ h => h.1.term_le hC h.2)
  exact ((((hc.entire hC).continuous.tendsto p).comp hx).prodMk_nhds hsum).mono_right
    (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
