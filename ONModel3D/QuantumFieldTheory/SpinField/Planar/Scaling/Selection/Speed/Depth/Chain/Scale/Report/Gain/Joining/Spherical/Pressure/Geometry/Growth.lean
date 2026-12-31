module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Connected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Until it covers a connected support, each closed metric
neighborhood acquires at least one child on the next step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset
open scoped Classical

variable {I E : Type*} [MetricSpace E] {G : Gas I}
    {S : Finset I} {x : I} {z : I → E} {r : ℝ}

def near (S : Finset I) (z : I → E) (x : I) (r : ℝ) (k : ℕ) :=
  S.filter fun y => dist (z y) (z x) ≤ (k:ℝ)*r

theorem growth (h : G.Connected S) (hz : ∀ i j, G.clash i j → dist (z i) (z j) ≤ r)
    (hx : x ∈ S) (k : ℕ) :
    min S.card (k+1) ≤ (near S z x r k).card := by
  have hr : 0 ≤ r := by simpa using hz x x (G.self _)
  have hi (k : ℕ) : x ∈ near S z x r k :=
    mem_filter.mpr ⟨hx,by rw [dist_self]; exact mul_nonneg (Nat.cast_nonneg _) hr⟩
  induction k with
  | zero =>
    exact (min_le_right _ _).trans (card_pos.mpr ⟨x,hi 0⟩)
  | succ k ih =>
    let U := near S z x r k
    let V := near S z x r (k+1)
    have hs : U ⊆ S := filter_subset _ _
    have ht : U ⊆ V := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,he.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ _)) hr)⟩
    by_cases he : S ⊆ U
    · exact (min_le_left _ _).trans (card_le_card (he.trans ht))
    have hm : (S \ U).Nonempty := sdiff_nonempty.mpr he
    have hl : U.card < V.card := by
      refine card_lt_card ⟨ht,fun hback => ?_⟩
      refine h.2 U (S \ U) ⟨x,hi k⟩ hm (union_sdiff_of_subset hs).symm ?_
      intro i hi j hj hc
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      apply hj'
      refine hback (mem_filter.mpr ⟨hj,(dist_triangle _ (z i) _).trans ?_⟩)
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (_*r) r]
      exact add_le_add (hz _ _ (G.symm hc)) (mem_filter.mp hi).2
    change min S.card (k+1) ≤ U.card at ih
    change min S.card (k+1+1) ≤ V.card
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
