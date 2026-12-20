module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Chart
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Induced
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Comparison

/-! Retain exactly the disjoint induced subgraphs up to and including the
interface. Every edge incident to an interior site is retained, as needed
in os/vector/bridge.md, lines 50–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}
open Twist (graphWeight)
variable {β : ℝ} {ρ : T → ℝ}

def reduced (β : ℝ) (p : Site →+ T) (ρ : T → ℝ) (k : Fin 3) (L w : ℕ)
    (t : K → ℤ) (e : T × Fin 3) : ℝ :=
  ∑ b, induced β p ρ (slab k L (t b) (w+1)) e

theorem reduced_nonneg (p : Site →+ T) (k : Fin 3) (L w : ℕ) (t : K → ℤ)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) : 0 ≤ reduced β p ρ k L w t :=
  fun e => Finset.sum_nonneg fun _ _ => induced_nonneg p _ hβ hρ e

omit [DecidableEq T] in
theorem coupling_le (p : Site →+ T) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    (e : T × Fin 3) : coupling β p ρ e ≤ β := by
  unfold coupling
  exact (mul_le_of_le_one_right (mul_nonneg hβ (hρ _)) (hb _)).trans
    (mul_le_of_le_one_right hβ (hb _))

namespace Chart

variable (H : Chart p k L w t)
include H

theorem reduced_eq (β : ℝ) (ρ : T → ℝ) (e : T × Fin 3) {b : K}
    (hx : e.1 ∈ region p k L (t b) (w+1)) :
    reduced β p ρ k L w t e = induced β p ρ (slab k L (t b) (w+1)) e := by
  have hw := H.pos
  refine Finset.sum_eq_single b ?_ (fun h => (h (Finset.mem_univ _)).elim)
  intro c _ hc
  apply ite_eq_right
  exact fun he => hc (H.unique (by omega : w+1 ≤ 8*w) (by omega) he.1 hx)

omit H in
theorem reduced_mem {e : T × Fin 3} (he : reduced β p ρ k L w t e ≠ 0) :
    e.1 ∈ layers p k L t (w+1) ∧ torusTarget p e ∈ layers p k L t (w+1) := by
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hm : e.1 ∈ region p k L (t b) (w+1) ∧ torusTarget p e ∈ region p k L (t b) (w+1) :=
    of_not_not fun h => hb (ite_eq_right h)
  exact ⟨mem_layers.mpr ⟨b,hm.1⟩,mem_layers.mpr ⟨b,hm.2⟩⟩

theorem reduced_le (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    reduced β p ρ k L w t ≤ coupling β p ρ := by
  intro e
  by_cases he : reduced β p ρ k L w t e = 0
  · exact he.trans_le (coupling_nonneg p hβ hρ e)
  obtain ⟨b,hb⟩ := mem_layers.mp (reduced_mem he).1
  exact (H.reduced_eq β ρ e hb).trans_le (induced_le _ _ hβ hρ _)

theorem reduced_incident (β : ℝ) (ρ : T → ℝ) (e : T × Fin 3)
    (he : e.1 ∈ layers p k L t w ∨ torusTarget p e ∈ layers p k L t w) :
    reduced β p ρ k L w t e = coupling β p ρ e := by
  obtain ⟨b,hb⟩ : ∃ b, e.1 ∈ region p k L (t b) w ∨
      torusTarget p e ∈ region p k L (t b) w := by
    rcases he with he | he
    · obtain ⟨b,hb⟩ := mem_layers.mp he
      exact ⟨b,.inl hb⟩
    · obtain ⟨b,hb⟩ := mem_layers.mp he
      exact ⟨b,.inr hb⟩
  have hu := torus_edge_inside p (slab k L (t b) w) e hb
  have hh := Finset.image_mono p (neighborhood_slab k L (t b) w)
  rw [H.reduced_eq β ρ e (b := b) (hh hu.1),induced,ite_eq_left ⟨hh hu.1,hh hu.2⟩]

theorem separates (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    Twist.Separates Prod.fst (torusTarget p) (coupling β p ρ) (reduced β p ρ k L w t)
      (layers p k L t 0) (layers p k L t w) (interface p k L t w) := by
  refine ⟨layers_mono _ _ _ _ (Nat.zero_le w),Finset.disjoint_sdiff,
    reduced_nonneg _ _ _ _ _ hβ hρ,H.reduced_le hβ hρ,?_,H.reduced_incident β ρ⟩
  intro e he
  rw [layers_union_interface]
  exact reduced_mem he

end Chart

variable [Fintype T]

theorem reduced_weight (β : ℝ) (p : Site →+ T) (ρ : T → ℝ) (k : Fin 3)
    (L w : ℕ) (t : K → ℤ) (z : T → Circle) :
    graphWeight Prod.fst (torusTarget p) (reduced β p ρ k L w t) z =
      ∏ b, graphWeight Prod.fst (torusTarget p) (induced β p ρ (slab k L (t b) (w+1))) z := by
  simp only [graphWeight, reduced, Finset.sum_mul, ← Real.exp_sum]
  rw [Finset.sum_comm]

theorem induced_congr (p : Site →+ T) (β : ℝ) (ρ : T → ℝ) (D : Finset Site)
    {z v : T → Circle} (he : ∀ i ∈ D.image p, z i = v i) :
    graphWeight Prod.fst (torusTarget p) (induced β p ρ D) z =
      graphWeight Prod.fst (torusTarget p) (induced β p ρ D) v := by
  refine Twist.graphWeight_congr _ _ _ fun e hn => ?_
  have hm : e.1 ∈ D.image p ∧ torusTarget p e ∈ D.image p :=
    of_not_not fun h => hn (ite_eq_right h)
  exact ⟨he _ hm.1,he _ hm.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
