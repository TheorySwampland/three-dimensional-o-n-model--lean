module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The horizontal slices converge locally uniformly even when the
second coordinate moves. Differentiating these one-variable slices
gives joint continuity and stability of the first partial derivative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {F : ι → Family} {H : Family}

private theorem pull {α : Type*} {M : Filter α} {u : α → ι}
    (ht : TendstoLocallyUniformly F H L) (hu : Tendsto u M L) :
    TendstoLocallyUniformly (fun a => F (u a)) H M := by
  intro U hU p
  obtain ⟨s,hs,h⟩ := ht U hU p
  exact ⟨s,hs,hu.eventually h⟩

private theorem moving (h : ∀ i, Entire (F i)) (hh : Entire H)
    (ht : TendstoLocallyUniformly F H L) {u : ι → ℂ × ℂ} {q : ℂ × ℂ}
    (hu : Tendsto u L (𝓝 q)) :
    Tendsto (fun i => jet 1 (F i) (u i)) L (𝓝 (jet 1 H q)) := by
  have hs : TendstoLocallyUniformly (fun i z => F i (z,(u i).2)) (fun z => H (z,q.2)) L := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
    have hi : Tendsto (Prod.fst : ι × ℂ → ι) (L ×ˢ 𝓝 z) L := tendsto_fst
    have hz : Tendsto (Prod.snd : ι × ℂ → ℂ) (L ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hp := hz.prodMk_nhds ((continuous_snd.continuousAt.tendsto.comp hu).comp hi)
    have he := (pull ht hi).tendsto_comp hh.continuous.continuousAt hp
    exact ((((hh.left q.2).continuous.tendsto z).comp hz).prodMk_nhds he).mono_right
      (nhds_le_uniformity _)
  have hd := tendstoLocallyUniformlyOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hs).deriv
    (Eventually.of_forall fun i => ((h i).left (u i).2).differentiableOn) isOpen_univ)
  simp only [jet, iteratedDeriv_one]
  exact hd.tendsto_comp (hh.left q.2).deriv.continuous.continuousAt
    (continuous_fst.continuousAt.tendsto.comp hu)

theorem continuous_jet_one (hh : Entire H) : Continuous (jet 1 H) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have ht : TendstoLocallyUniformly (fun _ : ℂ × ℂ => H) H (𝓝 q) := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x =>
      ⟨Set.univ,univ_mem,Eventually.of_forall fun _ _ _ => ?_⟩
    rwa [dist_self]
  exact moving (fun _ => hh) hh ht tendsto_id

theorem jet_one_tendsto (h : ∀ i, Entire (F i)) (hh : Entire H)
    (ht : TendstoLocallyUniformly F H L) :
    TendstoLocallyUniformly (fun i => jet 1 (F i)) (jet 1 H) L := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun q => ?_
  have hi : Tendsto (Prod.fst : ι × (ℂ × ℂ) → ι) (L ×ˢ 𝓝 q) L := tendsto_fst
  have hp : Tendsto (Prod.snd : ι × (ℂ × ℂ) → ℂ × ℂ) (L ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  have hv := moving (F := fun a : ι × (ℂ × ℂ) => F a.1)
    (fun a => h a.1) hh (pull ht hi) hp
  have hu := ((continuous_jet_one hh).tendsto q).comp hp
  exact (hu.prodMk_nhds hv).mono_right (nhds_le_uniformity (jet 1 H q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
