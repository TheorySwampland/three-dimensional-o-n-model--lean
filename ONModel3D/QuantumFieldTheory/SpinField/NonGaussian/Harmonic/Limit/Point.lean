module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Unique

/-! Simultaneous limits of all signed words at separated arguments. A single filter of scales is used throughout, independent of the labels and locations. -/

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

def sample (ν : ProbabilityMeasure (SpinConfiguration 2)) (q : ι → Label)
    (v : ℕ) (X : ι → Point 2) := kernel ν (2^v) q (index v ∘ X)

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α) (v : α → ℕ)
    (q : ι → Label) (X : ι → Point 2) :=
  limUnder f (fun a => sample ν q (v a) X)

structure Joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ)
    (f : Filter α) (v : α → ℕ) : Prop extends Sequence ν η f v where
  point : ∀ {ι : Type} [Fintype ι] (q : ι → Label) {X : ι → Point 2}, Function.Injective X →
    Tendsto (fun a => sample ν q (v a) X) f (𝓝 (value ν f v q X))

theorem bounded (h : Sequence ν η f v) (q : ι → Label) (hi : Function.Injective X)
    (hx : Lift f v x X) :
    ∃ M : ℝ, ∀ᶠ a in f, Spatial.read ν v q x a ∈ Set.Icc 0 M := by
  obtain ⟨C,hC,P,hP,hc⟩ := h.regular
  obtain ⟨t,ht,ht',hg⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds zero_lt_one).and (clear_small hi)).filter_mono nhdsWithin_le_nhds)).exists
  let A := C * (((Fintype.card ι:ℝ)+1)/t)^(Long.Profile.gain η)
  refine ⟨scale q (Real.sqrt A) A,?_⟩
  filter_upwards [hP,h.grows.eventually (hc.separated (ι := ι) ht ht'.le),hx.gap hg]
    with a hs hu he
  exact ⟨kernel_nonneg h.free ..,hu hs _ he q⟩

theorem compact {U : Ultrafilter α} (h : Sequence ν η U v) :
    Joint ν η U v := by
  refine ⟨h,?_⟩
  intro I _ q X hi
  obtain ⟨M,hm⟩ := bounded h q hi (lift_index h.grows X)
  let F := fun a => sample ν q (v a) X
  have he : Set.Icc 0 M ∈ U.map F := hm
  obtain ⟨u,_,hu⟩ := isCompact_Icc.ultrafilter_le_nhds' _ he
  rw [Ultrafilter.coe_map] at hu
  exact tendsto_nhds_limUnder (show ∃ u, Tendsto F U (𝓝 u) from ⟨u,hu⟩)

theorem along (hs : Sequence ν η f v) (hh : Tendsto h g f) : Sequence ν η g (v ∘ h) :=
  ⟨hs.free,hs.grows.comp hh,hh.eventually hs.selected,
    hs.regular.imp fun _ hc => ⟨hc.1,hc.2.comp hh⟩⟩

theorem Joint.moving (hu : Joint ν η f v) (hh : Tendsto h g f) (q : ι → Label)
    (hi : Function.Injective X) {z : β → ι → Site} (hz : Lift g (v ∘ h) z X) :
    Tendsto (fun a => kernel ν (2^(v (h a))) q (z a)) g (𝓝 (value ν f v q X)) := by
  have hs := along hu.toSequence hh
  have he := hs.rigid q hi _ _ hz (lift_index hs.grows X)
  have ht := (hu.point q hi).comp hh
  unfold Same at he
  simpa only [Spatial.read,sample,Function.comp_def,sub_add_cancel,zero_add] using he.add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit
end
