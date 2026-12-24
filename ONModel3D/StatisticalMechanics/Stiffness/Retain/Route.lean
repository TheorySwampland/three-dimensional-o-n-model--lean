module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two sites of a box are joined inside the box by a simple path of length at
most six times the radius, and the height at the start of a path bounds the
height at its end, up to the squares of the amplitudes on the path,
road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Directional (adjacent mem_adjacent)
open scoped Classical

variable {β s : ℝ} {a : Site → ℝ} {A : Set Site} {c u v x y : Site} {r : ℕ}

theorem tanh_pos (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

theorem adjacent_of_linked (h : (linked A).Adj x y) : y ∈ adjacent x := by
  obtain ⟨_, _, i, h | h⟩ := linked_adj.mp h
  · exact mem_adjacent.mpr ⟨i, .inl h⟩
  · exact mem_adjacent.mpr ⟨i, .inr (by rw [h, add_sub_cancel_right])⟩

private theorem route_length (hv : v ∈ move c (box r)) (n : ℕ) : ∀ u ∈ move c (box r),
    ∑ i, (u i - v i).natAbs = n →
      ∃ w : (linked (move c (box r) : Set Site)).Walk u v, w.length = n := by
  induction n with
  | zero =>
    intro u _ h
    have : u = v := funext fun i => by
      have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
      omega
    subst this
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro u hu h
    obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, (u i - v i).natAbs ≠ 0 := by
      by_contra hn
      push Not at hn
      rw [Finset.sum_eq_zero hn] at h
      omega
    have step (d : ℤ) (hd : d = 1 ∨ d = -1) (hs : (u i + d - v i).natAbs + 1 = (u i - v i).natAbs)
        (hb : |u i + d - c i| ≤ r) :
        ∃ w : (linked (move c (box r) : Set Site)).Walk u v, w.length = n + 1 := by
      let u' := u + Pi.single i d
      have hj (j : Fin 3) (hji : j ≠ i) : u' j = u j := by simp [u', hji]
      have hii : u' i = u i + d := by simp [u']
      have hu' : u' ∈ move c (box r) := mem_move_box.mpr fun j => by
        by_cases hji : j = i
        · subst hji; rwa [hii]
        · rw [hj j hji]; exact mem_move_box.mp hu j
      have hsum : ∑ j, (u' j - v j).natAbs = n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h ⊢
        rw [Finset.sum_congr rfl fun j hjm => by rw [hj j (Finset.ne_of_mem_erase hjm)], hii]
        omega
      obtain ⟨w, hw⟩ := ih u' hu' hsum
      refine ⟨.cons (linked_adj.mpr ⟨hu, hu', i, ?_⟩) w, by simp [hw]⟩
      rcases hd with rfl | rfl
      · exact .inl rfl
      · refine .inr ?_
        rw [add_assoc, ← Pi.single_add]
        simp
    have h₁ := abs_le.mp (mem_move_box.mp hu i)
    have h₂ := abs_le.mp (mem_move_box.mp hv i)
    rcases lt_or_gt_of_ne (show u i ≠ v i by omega) with hlt | hlt
    · exact step 1 (.inl rfl) (by omega) (abs_le.mpr ⟨by omega, by omega⟩)
    · exact step (-1) (.inr rfl) (by omega) (abs_le.mpr ⟨by omega, by omega⟩)

/-- A simple path inside a box between two of its sites. -/
theorem exists_route (hu : u ∈ move c (box r)) (hv : v ∈ move c (box r)) :
    ∃ w : (linked (move c (box r) : Set Site)).Walk u v, w.IsPath ∧ w.length ≤ 6 * r := by
  obtain ⟨w, hw⟩ := route_length hv _ u hu rfl
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans (hw.trans_le ?_)⟩
  refine (Finset.sum_le_card_nsmul _ _ (2*r) fun i _ => ?_).trans_eq ?_
  · have h₁ := abs_le.mp (mem_move_box.mp hu i)
    have h₂ := abs_le.mp (mem_move_box.mp hv i)
    omega
  · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

private theorem height_walk (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (w : (linked A).Walk u v) :
    Real.tanh β ^ w.length * (w.support.map a).prod ^ 2 * height β s a v ≤ height β s a u := by
  have ht : 0 ≤ Real.tanh β := Frozen.tanh_nonneg hβ
  induction w with
  | nil =>
    have h0 := height_nonneg hβ hs fun x => (ha x).1
    simp only [SimpleGraph.Walk.length_nil, pow_zero, one_mul, SimpleGraph.Walk.support_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_le_of_le_one_left (h0 _) (pow_le_one₀ (ha _).1 (ha _).2)
  | @cons x y z h p ih =>
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ih
      (mul_nonneg ht (sq_nonneg (a x)))).trans (height_neighbour hβ hs ha (adjacent_of_linked h)))
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, List.map_cons,
      List.prod_cons]
    ring

/-- The height passes along a simple path. -/
theorem height_path (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (w : (linked A).Walk u v) (hw : w.IsPath) :
    Real.tanh β ^ w.length * (∏ x ∈ w.support.toFinset, a x) ^ 2 * height β s a v ≤
      height β s a u := by
  rw [List.prod_toFinset _ hw.support_nodup]
  exact height_walk hβ hs ha w

/-- The sites of a fixed simple path between two sites of a box. -/
def route (c : Site) (r : ℕ) (u v : Site) : Finset Site :=
  if h : u ∈ move c (box r) ∧ v ∈ move c (box r) then
    (exists_route h.1 h.2).choose.support.toFinset else ∅

theorem route_subset (c : Site) (r : ℕ) (u v : Site) : route c r u v ⊆ move c (box r) := by
  unfold route
  split
  · rename_i h
    intro x hx
    have hr : (linked (move c (box r) : Set Site)).Reachable u x :=
      ((exists_route h.1 h.2).choose.takeUntil x (List.mem_toFinset.mp hx)).reachable
    exact reachable_mem hr h.1
  · exact Finset.empty_subset _

theorem route_card (c : Site) (r : ℕ) (u v : Site) : (route c r u v).card ≤ 6 * r + 1 := by
  unfold route
  split
  · rename_i h
    refine (List.toFinset_card_le _).trans ?_
    rw [SimpleGraph.Walk.length_support]
    exact Nat.succ_le_succ (exists_route h.1 h.2).choose_spec.2
  · simp

/-- The heights at two sites of a box, compared along the fixed path. -/
theorem height_route (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ move c (box r)) (hv : v ∈ move c (box r)) :
    Real.tanh β ^ (6 * r) * (∏ x ∈ route c r u v, a x) ^ 2 * height β s a v ≤
      height β s a u := by
  have h := (exists_route hu hv).choose_spec
  rw [route, dite_eq_left ⟨hu, hv⟩]
  refine le_trans ?_ (height_path hβ hs ha _ h.1)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (height_nonneg hβ hs (fun x => (ha x).1) v)
  exact pow_le_pow_of_le_one (Frozen.tanh_nonneg hβ) (Real.tanh_lt_one β).le h.2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
