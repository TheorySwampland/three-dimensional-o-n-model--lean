module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Definition
public import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Topology.Ultrafilter

/-! Simultaneous recurrence for a countable family of readings. A
countable basis is needed only in the space of observations, so the
underlying probability space can itself be a space of ultrafilters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open Filter MeasureTheory TopologicalSpace
open Scaling.FirstZero.Return (Tail)
open scoped Topology

private theorem ae_return {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {T : X → X} {μ : Measure X} (ht : Conservative T μ) {s : Set X}
    (hs : MeasurableSet s) {b : X → Y} (hb : Measurable b) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ U : Tail, (∀ᶠ n : ℕ in (U.val : Filter ℕ), T^[n] x ∈ s) ∧
      Tendsto (fun n : ℕ => b (T^[n] x)) (U.val : Filter ℕ) (𝓝 (b x)) := by
  have hr : ∀ o ∈ countableBasis Y, ∀ᵐ x ∂μ, x ∈ s ∩ b ⁻¹' o →
      ∃ᶠ n : ℕ in atTop, T^[n] x ∈ s ∩ b ⁻¹' o := fun _ ho =>
    ht.ae_mem_imp_frequently_image_mem
      (hs.inter (hb (isOpen_of_mem_countableBasis ho).measurableSet)).nullMeasurableSet
  filter_upwards [(ae_ball_iff (countable_countableBasis Y)).mpr hr] with x hx hxs
  have hc : MapClusterPt (b x) (atTop ⊓ 𝓟 {n : ℕ | T^[n] x ∈ s})
      (fun n => b (T^[n] x)) := by
    refine mapClusterPt_iff_frequently.mpr fun t ht => frequently_inf_principal.mpr ?_
    obtain ⟨o,ho,hxo,hot⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp ht
    exact (hx o ho ⟨hxs,hxo⟩).mono fun _ hn => ⟨hn.1,hot hn.2⟩
  obtain ⟨U,hU,hbU⟩ := mapClusterPt_iff_ultrafilter.mp hc
  exact ⟨⟨U,hU.trans inf_le_left⟩,le_principal_iff.mp (hU.trans inf_le_right),hbU⟩

/-- Both directions return inside the prescribed set and recover every
reading at the same point. -/
theorem recurrence {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ] (ht : MeasurePreserving T μ μ)
    {s : Set X} (hs : MeasurableSet s) (hp : μ s ≠ 0)
    (B : ℕ → X → ℝ) (hb : ∀ k, Measurable (B k)) :
    ∃ (x : X) (U V : Tail), x ∈ s ∧
      (∀ᶠ n : ℕ in (U.val : Filter ℕ), T^[n] x ∈ s) ∧
      (∀ᶠ n : ℕ in (V.val : Filter ℕ), T.symm^[n] x ∈ s) ∧
      (∀ k, Tendsto (fun n : ℕ => B k (T^[n] x)) (U.val : Filter ℕ) (𝓝 (B k x))) ∧
      (∀ k, Tendsto (fun n : ℕ => B k (T.symm^[n] x)) (V.val : Filter ℕ) (𝓝 (B k x))) := by
  have hi : MeasurePreserving T.symm μ μ := MeasurePreserving.symm T.toMeasurableEquiv ht
  have hm : Measurable (fun x k => B k x) := Measurable.of_eval hb
  obtain ⟨x,hx,h₁,h₂⟩ := ((frequently_ae_mem_iff.mpr hp).and_eventually
    ((ae_return ht.conservative hs hm).and (ae_return hi.conservative hs hm))).exists
  obtain ⟨U,hu,hU⟩ := h₁ hx
  obtain ⟨V,hv,hV⟩ := h₂ hx
  exact ⟨x,U,V,hx,hu,hv,tendsto_pi_nhds.mp hU,tendsto_pi_nhds.mp hV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
