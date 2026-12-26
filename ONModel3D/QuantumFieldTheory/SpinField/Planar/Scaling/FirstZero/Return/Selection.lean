module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Minimal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Read
public import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.Homeomorph.Lemmas

/-! Restrict the readings to a minimal closed invariant set before
choosing a point of relative continuity. Both return filters then work
simultaneously for every reading along the chosen orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

private theorem along {K : Set X} {x : K} {s : Set K} {B : X → ℝ}
    {T : X ≃ₜ X} {S : K ≃ₜ K} (he : Function.Semiconj (Subtype.val : K → X) S T)
    (hs : ∀ n : ℕ, S^[n] x ∈ s) (hb : ContinuousWithinAt (B ∘ Subtype.val) s x)
    {L : Filter ℕ} (ht : Tendsto (fun n : ℕ => T^[n] x.val) L (𝓝 x.val)) :
    Tendsto (fun n : ℕ => B (T^[n] x.val)) L (𝓝 (B x.val)) := by
  have hu : Tendsto (fun n : ℕ => S^[n] x) L (𝓝 x) :=
    tendsto_subtype_rng.mpr (ht.congr fun n => (he.iterate_right n x).symm)
  have hv := tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hs⟩
  exact (hb.tendsto.comp hv).congr fun n => congrArg B (he.iterate_right n x)

theorem selection [CompactSpace X] [T2Space X] [Nonempty X] (T : X ≃ₜ X) (B : ℕ → X → ℝ)
    (hb : ∀ k, @Measurable X ℝ (borel X) _ (B k)) :
    ∃ (x : X) (U V : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧ (V : Filter ℕ) ≤ atTop ∧
      Tendsto (fun n : ℕ => T^[n] x) (U : Filter ℕ) (𝓝 x) ∧
      Tendsto (fun n : ℕ => T.symm^[n] x) (V : Filter ℕ) (𝓝 x) ∧
      (∀ k, Tendsto (fun n : ℕ => B k (T^[n] x)) (U : Filter ℕ) (𝓝 (B k x))) ∧
      (∀ k, Tendsto (fun n : ℕ => B k (T.symm^[n] x)) (V : Filter ℕ) (𝓝 (B k x))) := by
  obtain ⟨K,hn,hc,he,hr⟩ := minimal T
  have := hn.coe_sort
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  have hK : K = T ⁻¹' K := by rw [← he, T.preimage_image, he]
  let S := T.sets hK
  have hm (k : ℕ) : @Measurable K ℝ (borel K) _ (B k ∘ Subtype.val) :=
    (hb k).comp continuous_subtypeVal.borel_measurable
  obtain ⟨x,s,hs,hp,hq⟩ := read S (fun k => B k ∘ Subtype.val) hm
  obtain ⟨hu,hv⟩ := hr x.val x.property
  obtain ⟨U,hU,hU'⟩ := mapClusterPt_iff_ultrafilter.mp hu
  obtain ⟨V,hV,hV'⟩ := mapClusterPt_iff_ultrafilter.mp hv
  exact ⟨x.val,U,V,hU,hV,hU',hV',fun k => along (fun _ => rfl) hp (hs k) hU',
    fun k => along (fun _ => rfl) hq (hs k) hV'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return
