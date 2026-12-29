module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Continuation.Evaluation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The approximating coefficients depend only on the domain,
the target point and the precision. In particular a single family
works for all entries of a reflected Gram matrix. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Continuation

open Complex Filter Metric Set
open scoped BoundedContinuousFunction Topology

variable {U : Set ℂ} {z : ℂ} {ε : ℝ}

theorem approximate (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U)
    (hz : z ∈ U) (hε : 0 < ε) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (a : Fin n → ℂ), (∀ i, (t i : ℂ) ∈ U) ∧
      ∀ (f : ℂ → ℂ) (C : ℝ), 0 < C → DifferentiableOn ℂ f U →
        (∀ w ∈ U, ‖f w‖ ≤ C) → ‖f z - ∑ i, a i * f (t i)‖ ≤ ε*C := by
  classical
  let H := {f : ℂ → ℂ // DifferentiableOn ℂ f U ∧ ∀ w ∈ U, ‖f w‖ ≤ 1}
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  let F (w : ℂ) : H →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => U.indicator i.val w) 1 (fun i => by
      by_cases hw : w ∈ U
      · rw [indicator_of_mem hw]
        exact i.property.2 w hw
      simp [hw])
  have hf (i : H) (w : ℂ) (hw : w ∈ U) : F w i = i.val w := indicator_of_mem hw _
  have hd : DifferentiableOn ℂ F U := bounded ho
    (fun i => i.property.1.congr (hf i))
    (fun i w hw => (hf i w hw) ▸ i.property.2 w hw)
  obtain ⟨p,hp,hclose⟩ := Metric.mem_closure_iff.mp (in_span ho hc h₀ hz hd) ε hε
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let e := (Fintype.equivFin c.support).symm
  refine ⟨_,fun i => (e i).val.val,fun i => c (e i).val,fun i => (e i).val.property,?_⟩
  intro f C hC hd' hb
  let i : H := ⟨fun w => f w / C,hd'.div_const _,by
    intro w hw
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le,div_le_one hC]
    exact hb w hw⟩
  rw [dist_eq_norm_sub] at hclose
  have h := (BoundedContinuousFunction.norm_coe_le_norm _ i).trans hclose.le
  rw [sub_apply,hf i _ hz,Finsupp.sum,
    ← Finset.sum_attach] at h
  change ‖i.val z - (∑ x : c.support, c x.val • F (x.val.val : ℂ)) i‖ ≤ ε at h
  rw [← Equiv.sum_comp e] at h
  have he (j) : F ((e j).val.val : ℂ) i = f (e j).val.val / C := hf i _ (e j).val.property
  simp only [sum_apply,smul_apply,smul_eq_mul,
    he,i,← mul_div_assoc,← Finset.sum_div,← sub_div,
    norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le] at h
  exact (div_le_iff₀ hC).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Continuation
