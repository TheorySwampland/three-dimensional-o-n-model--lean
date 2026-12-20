module

public import QFTInfra.Foundation.Spacetime
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! A direction avoiding every line spanned by a difference of marked
points gives a uniform gap for relative translation of a chosen pair.
Coincidences within the pair or among the other slots are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation
open scoped Topology

theorem exists_escape_direction {n : ℕ} (x : Config 2 n) (i j : Fin n)
    (hx : ∀ k : Fin n, k ≠ i → k ≠ j → x i ≠ x k ∧ x j ≠ x k) :
    ∃ (w : Point 2) (δ : ℝ), w ≠ 0 ∧ 0 < δ ∧ ∀ k : Fin n, k ≠ i → k ≠ j → ∀ t : ℝ,
      δ ≤ dist (x i + t • w) (x k) ∧ δ ≤ dist (x j + t • w) (x k) := by
  let p (ab : Fin n × Fin n) := Submodule.span ℝ ({x ab.2 - x ab.1} : Set (Point 2))
  have hp (ab : Fin n × Fin n) : p ab ≠ ⊤ := by
    apply (span_lt_top_of_card_lt_finrank _).ne
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  have hw0 : w ≠ 0 := fun h => hw (i,i) (h.symm ▸ (p (i,i)).zero_mem)
  let L := Submodule.span ℝ ({w} : Set (Point 2))
  have havoid (a b : Fin n) (hab : x a ≠ x b) : x b - x a ∉ L := by
    intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      exact hab (sub_eq_zero.mp ht.symm).symm
    apply hw (a,b)
    exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [← ht,inv_smul_smul₀ ht0]⟩
  have hnear : ∀ᶠ z : Point 2 in 𝓝 0, ∀ a b : Fin n, x a ≠ x b → x b - x a + z ∉ L := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun hab => ?_
    have hc : Continuous fun z : Point 2 => x b - x a + z := continuous_const.add continuous_id
    have ho := L.isClosed_of_finiteDimensional.isOpen_compl
    exact (hc.tendsto 0).eventually (ho.mem_nhds (by simpa only [add_zero] using! havoid a b hab))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hd (a b : Fin n) (hab : x a ≠ x b) (t : ℝ) : δ ≤ dist (x a + t • w) (x b) := by
    apply le_of_not_gt
    intro h
    have he : x a + t • w - x b ∈ Metric.ball (0 : Point 2) δ := by
      rwa [Metric.mem_ball,dist_zero_right,← dist_eq_norm]
    apply hball he a b hab
    rw [show x b - x a + (x a + t • w - x b) = t • w by abel]
    exact Submodule.mem_span_singleton.mpr ⟨t,rfl⟩
  exact ⟨w,δ,hw0,hδ,fun k hi hj t => ⟨hd i k (hx k hi hj).1 t,hd j k (hx k hi hj).2 t⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
