module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Trace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Spread

/-! Discard candidate families outside the injective chart without losing a path witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

structure Family (r R k : ℕ) (A : Finset (Finset Site)) : Prop where
  positive : 0 < k
  small : 2 * r * k^4 ≤ R
  large : R < 32 * r * k^4
  count : A.card ≤ Scalar.spreadCount ^ k
  good : ∀ C ∈ A, C.card = k ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
    (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (r:ℝ)^2
  inside : ∀ C ∈ A, cells r C ⊆ box (3*R)
  visit : ∀ P : Set Site, 0 ∈ P → P ⊆ (box (R+1) : Set Site) →
    (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ R → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ A, ∀ c ∈ C, ∃ z ∈ P, z ∈ move c (box r)

theorem family (hr : 1 ≤ r) (hR : 2*r ≤ R) : ∃ k A, Family r R k A := by
  obtain ⟨k,A,hk,hs,hl,hc,hg,hv⟩ := Scalar.exists_spread 0 hr hR
  refine ⟨k,A.filter (fun C => cells r C ⊆ box (3*R)),hk,hs,hl,
    (Finset.card_filter_le ..).trans hc, fun C h => hg C (Finset.mem_filter.mp h).1,
    fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro P h₀ hP hp
  obtain ⟨C,hC,h⟩ := hv P h₀ hp
  refine ⟨C,Finset.mem_filter.mpr ⟨hC,?_⟩,h⟩
  intro u hu
  obtain ⟨c,hc,hcu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨v,hv,hcv⟩ := h c hc
  have hv' := mem_box_norm.mp (hP hv)
  rw [mem_box_norm]
  have hu' := Scalar.mem_cell_iff.mp hcu
  have hcv' := Scalar.mem_cell_iff.mp hcv
  have he : (r:ℝ)+r+(R+1 : ℕ) ≤ ((3*R:ℕ):ℝ) := by exact_mod_cast (by omega : r+r+(R+1) ≤ 3*R)
  rw [← dist_zero_right]
  rw [← dist_zero_right] at hv'
  exact (dist_triangle u v 0).trans ((add_le_add ((dist_triangle_right u v c).trans
    (add_le_add hu' hcv')) hv').trans he)

theorem Family.witness (h : Family r R k A) (hy : Far x y p R)
    (hn : some x ∉ (wire p).component o)
    (hr : ((wire p).graph o).Reachable (some x) (some y)) :
    ∃ C ∈ A, ∀ c ∈ C, ∃ z ∈ move c (box r),
      ((wire p).graph o).Reachable (some x) (some (place x p z)) := by
  obtain ⟨z,hz,hd⟩ := hits_radius hy hn hr
  obtain ⟨C,hC,hc⟩ := h.visit (reached x p o R) SimpleGraph.Reachable.rfl reached_box
    (Scalar.component_spread hz hd)
  refine ⟨C,hC,fun c h' => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hc c h'
  exact ⟨w,hw',reached_wire hw⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
