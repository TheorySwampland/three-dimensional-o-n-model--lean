module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Point

/-! Moving lattice convergence implies local uniform convergence and continuity on every separated set. The sampled functions themselves may jump at cell boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

open Spatial
variable {β : Type*} {g : Filter β} {h : β → α} {D : ℝ}
variable [Fintype ι] {q : ι → Label}

theorem Joint.diagonal (u : Joint ν η f v) (q : ι → Label) (hi : Function.Injective X) :
    Tendsto (fun a : α × (ι → Point 2) => sample ν q (v a.1) a.2)
      (f ×ˢ 𝓝 X) (𝓝 (value ν f v q X)) := by
  refine u.moving tendsto_fst q hi
    (z := fun a => index (v a.1) ∘ a.2) (fun i => ?_)
  exact grid_limit (u.grows.comp tendsto_fst)
    (((continuous_apply i).tendsto X).comp tendsto_snd)

variable {W : Set (ι → Point 2)} [f.NeBot]

theorem Joint.near (u : Joint ν η f v) (q : ι → Label) (hi : Function.Injective X)
    (hd : ∀ Y ∈ W, Function.Injective Y) {ε : ℝ} (he : 0 < ε) :
    ∃ V ∈ 𝓝[W] X,
      (∀ Y ∈ V, dist (value ν f v q Y) (value ν f v q X) ≤ ε) ∧
      ∀ᶠ a in f, ∀ Y ∈ V, dist (sample ν q (v a) Y) (value ν f v q X) < ε := by
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp
    (u.diagonal q hi) ε he)
  refine ⟨{Y | B Y} ∩ W,inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin,?_,
    hA.mono fun _ ha _ hy => h ha hy.1⟩
  intro Y hy
  exact le_of_tendsto ((u.point q (hd Y hy.2)).dist tendsto_const_nhds)
    (hA.mono fun _ ha => (h ha hy.1).le)

theorem Joint.continuous (u : Joint ν η f v) (q : ι → Label)
    (hd : ∀ Y ∈ W, Function.Injective Y) : ContinuousOn (value ν f v q) W := by
  intro X hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨V,hV,h,_⟩ := u.near q (hd X hx) hd (half_pos he)
  exact mem_of_superset hV fun Y hY => (h Y hY).trans_lt (half_lt_self he)

theorem Joint.locally (u : Joint ν η f v) (q : ι → Label)
    (hd : ∀ Y ∈ W, Function.Injective Y) :
    TendstoLocallyUniformlyOn (fun a => sample ν q (v a)) (value ν f v q) f W := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he X hx => ?_
  obtain ⟨V,hV,h,hh⟩ := u.near q (hd X hx) hd (half_pos he)
  refine ⟨V,hV,hh.mono fun a ha Y hy => ?_⟩
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (h Y hy) (ha Y hy)).trans_eq (add_halves ε))

theorem Joint.uniform (u : Joint ν η f v) (q : ι → Label)
    (hd : ∀ Y ∈ W, Function.Injective Y) (hD : IsCompact W) :
    TendstoUniformlyOn (fun a => sample ν q (v a)) (value ν f v q) f W :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hD).mp (u.locally q hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit
end
