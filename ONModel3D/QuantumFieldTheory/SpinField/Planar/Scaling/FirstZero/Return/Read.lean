module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! A countable collection of Borel readings is continuous on a common
residual set. Pulling this set back along all iterates of a homeomorphism
and its inverse keeps a whole two-sided orbit in the set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter TopologicalSpace
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_on_residual (B : ℕ → X → ℝ)
    (hb : ∀ k, @Measurable X ℝ (borel X) _ (B k)) :
    ∃ s ∈ residual X, ∀ k, ContinuousOn (B k) s := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have ho (k : ℕ) (U : countableBasis ℝ) :
      ∃ V : Set X, IsOpen V ∧ ∀ᶠ x in residual X, B k x ∈ U.val ↔ x ∈ V := by
    have hm : MeasurableSet (B k ⁻¹' U.val) :=
      (hb k) (isOpen_of_mem_countableBasis U.property).measurableSet
    obtain ⟨V,hV,he⟩ := hm.residualEq_isOpen
    exact ⟨V,hV,eventuallyEqSet_iff.mp he⟩
  choose V hV he using ho
  let s := {x : X | ∀ k (U : countableBasis ℝ), B k x ∈ U.val ↔ x ∈ V k U}
  have hs : ∀ᶠ x in residual X, x ∈ s :=
    eventually_countable_forall.mpr fun k => eventually_countable_forall.mpr (he k)
  refine ⟨s,hs,fun k x hx => ?_⟩
  intro W hW
  obtain ⟨u,hu,hx',huW⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp hW
  let U : countableBasis ℝ := ⟨u,hu⟩
  have hn := (hV k U).mem_nhds ((hx k U).mp hx')
  change B k ⁻¹' W ∈ 𝓝[s] x
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y hy hy'
  exact huW ((hy k U).mpr hy')

theorem read [CompactSpace X] [T2Space X] [Nonempty X] (T : X ≃ₜ X) (B : ℕ → X → ℝ)
    (hb : ∀ k, @Measurable X ℝ (borel X) _ (B k)) :
    ∃ x : X, ∃ s : Set X, (∀ k, ContinuousWithinAt (B k) s x) ∧
      (∀ n : ℕ, T^[n] x ∈ s) ∧ (∀ n : ℕ, T.symm^[n] x ∈ s) := by
  obtain ⟨s,hs,hc⟩ := continuous_on_residual B hb
  have orbit (H : X ≃ₜ X) : ∀ᶠ x in residual X, ∀ n : ℕ, H^[n] x ∈ s := by
    have h : Tendsto H (residual X) (residual X) := H.residual_map_eq.le
    exact eventually_countable_forall.mpr fun n => h.iterate n hs
  obtain ⟨x,hx,hy⟩ := (dense_of_mem_residual ((orbit T).and (orbit T.symm))).nonempty
  exact ⟨x,s,fun k => hc k x (hx 0),hx,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return
