module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Odd
import Mathlib.Tactic.Linarith

/-! The component of a source either meets the exterior or contains the
other source. Lattice distances along a path pass through every intermediate
integer. See continuity/scalar-variance/finite.md, lines 19–26 and 73–77. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {l : ℕ} {x y : Site} {D : Bits l}

theorem ghost_of_exterior (F ω : Bits l) {z : Site} (hz : z ∉ box l)
    (hr : (graph (edges D)).Reachable x z) : x ∈ ghost D F ω :=
  ⟨z, hz, hr.symm.mono (graph_le_openGraph D F ω)⟩

theorem sourced.reachable (h : sourced D x y)
    (hs : ∀ z, (graph (edges D)).Reachable x z → z ∈ box l) :
    (graph (edges D)).Reachable x y := by
  classical
  let R := (graph (edges D)).Reachable x
  let η : BoxConfig l := fun z => if R z.val then false else true
  have hv (z : Site) : monomial (atom l z) η = if R z then -1 else 1 := by
    by_cases hz : z ∈ box l
    · rw [mono_atom hz]
      by_cases hr : R z <;> simp [η, hr, sign]
    · have hn : ¬ R z := fun hr => hz (hs z hr)
      rw [atom, dite_eq_right hz, monomial_zero, ite_eq_right hn]
  have hp : (∏ e : ↥(bonds l), if D e then monomial (term l e.val) η else 1) = 1 := by
    refine Finset.prod_eq_one fun e _ => ?_
    split
    · rename_i he
      have he' : (graph (edges D)).Adj e.val.1 (target e.val) :=
        graph_mem_iff.mpr (mem_edges.mpr he)
      have hiff : R e.val.1 ↔ R (target e.val) :=
        ⟨fun h => h.trans he'.reachable, fun h => h.trans he'.reachable.symm⟩
      rw [term, monomial_add, hv, hv, propext hiff]
      split <;> norm_num
    · rfl
  have hx : R x := .rfl
  by_contra hy
  have hy' : ¬ R y := hy
  have hh := h η
  rw [hp, monomial_add, hv, hv, ite_eq_left hx, ite_eq_right hy'] at hh
  norm_num at hh

private theorem lattice_gap {u v : Site} {a : ℕ} (h : dist u v < (a:ℝ)+1) :
    dist u v ≤ (a:ℝ) := by
  refine (dist_pi_le_iff (Nat.cast_nonneg a)).mpr fun i => ?_
  have hi := (dist_pi_lt_iff (by positivity : 0 < (a:ℝ)+1)).mp h i
  rw [Int.dist_eq] at hi ⊢
  norm_cast at hi ⊢
  omega

theorem graph_intermediate {s : Set LatticeBond} {a : ℕ}
    (h : (graph s).Reachable x y) (ha : (a:ℝ) ≤ dist x y) :
    ∃ z, (graph s).Reachable x z ∧ dist x z = (a:ℝ) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    rw [dist_self] at ha
    exact ⟨x, .rfl, (dist_self x).trans (le_antisymm (Nat.cast_nonneg _) ha)⟩
  | @tail u v h huv ih =>
    rcases le_or_gt (a:ℝ) (dist x u) with hu | hu
    · exact ih hu
    · exact ⟨v, ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr h).trans huv.reachable,
        le_antisymm (lattice_gap ((dist_triangle x u v).trans_lt
          (add_lt_add_of_lt_of_le hu (graph_step huv)))) ha⟩

theorem component_spread {s : Set LatticeBond} {L : ℕ}
    (h : (graph s).Reachable x y) (hl : dist x y = (L:ℝ)) :
    ∀ p ∈ {z | (graph s).Reachable x z}, ∀ a : ℕ, 2*a ≤ L →
      ∃ q ∈ {z | (graph s).Reachable x z}, dist p q = (a:ℝ) := by
  intro p hp a ha
  change (graph s).Reachable x p at hp
  have hfar : ∃ z, (graph s).Reachable p z ∧ (a:ℝ) ≤ dist p z := by
    rcases le_or_gt (a:ℝ) (dist p x) with hx | hx
    · exact ⟨x, hp.symm, hx⟩
    · have hn : 2 * (a:ℝ) ≤ (L:ℝ) := by exact_mod_cast ha
      exact ⟨y, hp.symm.trans h, by linarith [dist_triangle_left x y p]⟩
  obtain ⟨z,hz,hd⟩ := hfar
  obtain ⟨q,hq,he⟩ := graph_intermediate hz hd
  exact ⟨q,hp.trans hq,he⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
