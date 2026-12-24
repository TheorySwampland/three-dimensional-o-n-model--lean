module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Agent
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The difference of a function between the representatives of two neighbours is
paid by its differences over the bonds of a path around the block. The bonds lie
in a region of bonds without low ends near the given bond, road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {A D L B : Set Site} {x y z : Site} {l : ℕ}

/-- The square of the difference along a simple path. -/
theorem path_jump (w : (linked A).Walk x y) (hw : w.IsPath) {F : Finset LatticeBond}
    (hF : ∀ e : LatticeBond, e.1 ∈ w.support → target e ∈ w.support → e ∈ F) (u : Site → ℝ) :
    (u y - u x) ^ 2 ≤ w.length * ∑ e ∈ F, (u (target e) - u e.1) ^ 2 := by
  have hsum : ∀ {x y : Site} (w : (linked A).Walk x y),
      (w.darts.map fun d => u d.snd - u d.fst).sum = u y - u x := by
    intro x y w
    induction w with
    | nil => simp
    | cons h p ih => simp [ih]
  have hnd : w.darts.Nodup := SimpleGraph.Walk.darts_nodup_of_support_nodup hw.support_nodup
  have hedge : (w.darts.map SimpleGraph.Dart.edge).Nodup := hw.isTrail.edges_nodup
  have h1 (d : (linked A).Dart) : ∃ e : LatticeBond, s(d.fst, d.snd) = s(e.1, target e) := by
    obtain ⟨e, _, he⟩ := d.adj
    exact ⟨e, he⟩
  choose φ hφ using h1
  have hval (d : (linked A).Dart) :
      (u (target (φ d)) - u (φ d).1) ^ 2 = (u d.snd - u d.fst) ^ 2 := by
    rcases Sym2.eq_iff.mp (hφ d) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2]
      ring
  have hinj : Set.InjOn φ (w.darts.toFinset : Set (linked A).Dart) := by
    intro d hd d' hd' h
    refine List.inj_on_of_nodup_map hedge (List.mem_toFinset.mp hd) (List.mem_toFinset.mp hd') ?_
    change s(d.fst, d.snd) = s(d'.fst, d'.snd)
    rw [hφ d, hφ d', h]
  have hmem : ∀ d ∈ w.darts.toFinset, φ d ∈ F := by
    intro d hd
    have hd := List.mem_toFinset.mp hd
    have h1 := w.dart_fst_mem_support_of_mem_darts hd
    have h2 := w.dart_snd_mem_support_of_mem_darts hd
    rcases Sym2.eq_iff.mp (hφ d) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hF _ (h3 ▸ h1) (h4 ▸ h2)
    · exact hF _ (h4 ▸ h2) (h3 ▸ h1)
  rw [← hsum w, ← List.sum_toFinset _ hnd]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have hc : w.darts.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_darts]
  rw [hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_congr rfl fun d _ => hval d, ← Finset.sum_image hinj
    (f := fun e : LatticeBond => (u (target e) - u e.1) ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
    fun _ _ _ => sq_nonneg _

/-- The radius bounds every filled component within distance two. -/
theorem radius_spec (hD : Tame D) {a : Site} (ha : a ∈ D) (hy : y ∈ hull D a)
    (hxy : dist x y ≤ 2) (hz : z ∈ hull D a) : dist x z ≤ radius D x := by
  have hn : {l : ℕ | ∀ a ∈ D, (∃ y ∈ hull D a, dist x y ≤ 2) → ∀ y ∈ hull D a,
      dist x y ≤ l}.Nonempty := by
    let U : Set Site := ⋃ z ∈ move x (box 2), ⋃₀ {B | z ∈ B ∧ ∃ a ∈ D, B = hull D a}
    have hU : U.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun z _ =>
      (hD.local_finite z).sUnion fun B hB => by
        obtain ⟨_, a, ha, rfl⟩ := hB
        exact fill_finite (hD.finite a ha)
    obtain ⟨l, hl⟩ := finite_box hU x
    refine ⟨l, fun a ha ⟨y, hy, hxy⟩ z hz => ?_⟩
    rw [dist_comm]
    refine Scalar.mem_cell_iff.mp (hl (Set.mem_biUnion (x := y) (Scalar.mem_cell_iff.mpr ?_)
      ⟨hull D a, ⟨hy, a, ha, rfl⟩, hz⟩))
    rw [dist_comm]
    simpa using hxy
  exact Nat.sInf_mem hn a ha ⟨y, hy, hxy⟩ z hz

/-- Some box around x contains no large radius. -/
def HasReach (D : Set Site) (x : Site) : Prop := ∃ l, ∀ z, dist x z ≤ (l + 2 : ℕ) → radius D z ≤ l

theorem reach_spec (h : HasReach D x) (hz : dist x z ≤ (reach D x + 2 : ℕ)) :
    radius D z ≤ reach D x := Nat.sInf_mem (s := {l | ∀ z, dist x z ≤ (l + 2 : ℕ) → radius D z ≤ l})
  h z hz

theorem radius_le_reach (h : HasReach D x) : radius D x ≤ reach D x :=
  reach_spec h (by rw [dist_self]; positivity)

/-- The bonds without low ends which may carry the detour of a bond at x. -/
def region (L : Set Site) (x : Site) : Finset LatticeBond :=
  (move x (box (reach (near L 2) x + 2)) ×ˢ (Finset.univ : Finset (Fin 3))).filter fun f =>
    dist x f.1 ≤ radius (near L 2) f.1 + 1 ∧ f.1 ∉ L ∧ target f ∉ L

theorem mem_region {f : LatticeBond} : f ∈ region L x ↔
    dist x f.1 ≤ (reach (near L 2) x + 2 : ℕ) ∧ dist x f.1 ≤ radius (near L 2) f.1 + 1 ∧
      f.1 ∉ L ∧ target f ∉ L := by
  rw [region, Finset.mem_filter, Finset.mem_product, Scalar.mem_cell_iff, dist_comm f.1]
  simp

/-- Two outer neighbours of a block next to x are compared inside the region. -/
theorem outer_jump (hD : Tame (near L 2)) (hr : HasReach (near L 2) x)
    (hB : Block (near L 2) B) (hy : y ∈ B) (hxy : dist x y ≤ 1) {c d : Site} (hc : c ∈ outer B)
    (hd : d ∈ outer B) (u : Site → ℝ) :
    (u d - u c) ^ 2 ≤ (2 * (reach (near L 2) x : ℝ) + 5) ^ 3 *
      ∑ f ∈ region L x, (u (target f) - u f.1) ^ 2 := by
  have hB' := hB
  obtain ⟨⟨a, ha, hBa⟩, _⟩ := hB'
  have hb : B ⊆ (move x (box (reach (near L 2) x)) : Set Site) := by
    intro z hz
    refine Scalar.mem_cell_iff.mpr ?_
    rw [dist_comm]
    refine (radius_spec hD ha (hBa ▸ hy) (hxy.trans (by norm_num)) (hBa ▸ hz)).trans ?_
    exact_mod_cast radius_le_reach hr
  obtain ⟨w, hw, hl, hs⟩ := outer_path hB.joined (hB.compl_joined hD) hb hc hd
  refine (path_jump w hw (F := region L x) (fun f h1 h2 => ?_) u).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have h3 := hs _ h1
    refine mem_region.mpr ⟨?_, ?_, rim_high hD hB h3, rim_high hD hB (hs _ h2)⟩
    · rw [dist_comm]
      exact Scalar.mem_cell_iff.mp (rim_subset hb h3)
    · obtain ⟨b, hbB, hbd⟩ := rim_near h3
      have := radius_spec hD ha (hBa ▸ hbB) hbd (hBa ▸ hy)
      rw [dist_comm x]
      linarith [dist_triangle f.1 y x, dist_comm x y]
  · exact_mod_cast hl.le

/-- The difference between the representatives of two neighbours. -/
theorem agent_jump (hD : Tame (near L 2)) (e : LatticeBond) (hr : HasReach (near L 2) e.1)
    (u : Site → ℝ) :
    (u (agent (near L 2) (target e)) - u (agent (near L 2) e.1)) ^ 2 ≤
      (2 * (reach (near L 2) e.1 : ℝ) + 5) ^ 3 *
        ∑ f ∈ region L e.1, (u (target f) - u f.1) ^ 2 := by
  have ha : (linked Set.univ).Adj e.1 (target e) :=
    linked_step (Set.mem_univ _) (Set.mem_univ _)
  have hd : dist e.1 (target e) ≤ 1 := Scalar.graph_step ha
  by_cases h1 : e.1 ∈ retained (near L 2)
  · by_cases h2 : target e ∈ retained (near L 2)
    · rw [agent_retained h1, agent_retained h2]
      have hm : e ∈ region L e.1 := mem_region.mpr ⟨by rw [dist_self]; positivity,
        by rw [dist_self]; positivity, retained_near h1 (by simp), retained_near h2 (by simp)⟩
      refine (Finset.single_le_sum (f := fun f : LatticeBond => (u (target f) - u f.1) ^ 2)
        (fun _ _ => sq_nonneg _) hm).trans (le_mul_of_one_le_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ ?_))
      have : (0:ℝ) ≤ reach (near L 2) e.1 := Nat.cast_nonneg _
      linarith
    · obtain ⟨B, hB, hx⟩ := exists_block_mem hD h2
      have hn : e.1 ∉ B := fun h => hB.not_retained h h1
      refine outer_jump hD hr hB hx hd ?_ (agent_outer hD hB hx) u
      rw [agent_retained h1]
      exact ⟨hn, _, hx, ha.symm⟩
  · obtain ⟨B, hB, hx⟩ := exists_block_mem hD h1
    by_cases h2 : target e ∈ B
    · rw [agent_block hD hB h2 hx, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have ho : target e ∈ outer B := ⟨h2, _, hx, ha⟩
      refine outer_jump hD hr hB hx (by simp) (agent_outer hD hB hx) ?_ u
      rwa [agent_retained (hB.outer_retained hD ho)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
