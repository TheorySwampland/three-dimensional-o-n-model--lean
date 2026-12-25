module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Closed

/-! The paths which miss some of the marks of a label have small weight in thin tubes, the
second formula of lemma four of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (weight edge Tight Neutral gap dist Good good_of_neutral)
open scoped Classical

variable {V : Type*}

/-- The next mark on a path. -/
def follow : List V → V → Option V
  | [], _ => none
  | a :: l, v => if v = a then l.head? else follow l v

/-- The product of the edges of a path. -/
def travel (d : V → V → ℝ) : List V → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: l => (d a b)⁻¹ * travel d (b :: l)

theorem follow_mem {l : List V} {v w : V} (h : follow l v = some w) : w ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [follow])
  | cons a l ih =>
    rw [follow] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_head? h)
    · exact List.mem_cons_of_mem _ (ih h)

theorem follow_ne {l : List V} (hl : l.Nodup) (v : V) : follow l v ≠ some v := by
  induction l with
  | nil => simp [follow]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [follow]
    split_ifs with h
    · exact fun h1 => ha (h ▸ List.mem_of_mem_head? h1)
    · exact ih hl

/-- A set which contains the next marks of its marks does not meet the path. -/
theorem follow_open {l : List V} (hl : l.Nodup) {A : Finset V}
    (hA : ∀ v ∈ A, v ∈ l → ∃ w ∈ A, follow l v = some w) : ∀ v ∈ l, v ∉ A := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have h1 : ∀ v ∈ l, v ∉ A := ih hl fun v hv hvl => by
      obtain ⟨w, hw, h⟩ := hA v hv (List.mem_cons_of_mem _ hvl)
      rw [follow, ite_eq_right (fun h' : v = a => ha (h' ▸ hvl))] at h
      exact ⟨w, hw, h⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · intro hvA
      obtain ⟨w, hw, h⟩ := hA v hvA List.mem_cons_self
      rw [follow, ite_eq_left rfl] at h
      exact h1 w (List.mem_of_mem_head? h) hw
    · exact h1 v hv

variable [Fintype V]

/-- The next mark on the path or on the circles of the other marks. -/
def onward (l : List V) (τ : Equiv.Perm {v // v ∉ l}) (v : V) : Option V :=
  if h : v ∈ l then follow l v else some (τ ⟨v, h⟩).val

variable {l : List V} {τ : Equiv.Perm {v // v ∉ l}}

omit [Fintype V] in
theorem onward_path {v : V} (h : v ∈ l) : onward l τ v = follow l v := by rw [onward, dite_eq_left h]

omit [Fintype V] in
theorem onward_rest {v : V} (h : v ∉ l) : onward l τ v = some (τ ⟨v, h⟩).val := by
  rw [onward, dite_eq_right h]

omit [Fintype V] in
theorem onward_side {v w : V} (h : onward l τ v = some w) : v ∈ l ↔ w ∈ l := by
  by_cases hv : v ∈ l
  · rw [onward_path hv] at h
    exact ⟨fun _ => follow_mem h, fun _ => hv⟩
  · rw [onward_rest hv] at h
    obtain rfl := Option.some.inj h
    exact ⟨fun h' => absurd h' hv, fun h' => absurd h' (τ ⟨v, hv⟩).2⟩

omit [Fintype V] in
theorem onward_neutral (hl : l.Nodup) {c : V → ZMod 3} (h : Quiet τ fun v => c v.val) :
    Neutral (onward l τ) c := fun A hA => by
  have h1 := follow_open hl (A := A) fun v hv hvl => by
    obtain ⟨w, hw, h⟩ := hA v hv
    exact ⟨w, hw, by rwa [onward_path hvl] at h⟩
  have h2 : ∀ v ∈ A, v ∉ l := fun v hv hvl => h1 v hvl hv
  have h3 := h (A.subtype fun v => v ∉ l) fun v hv => by
    rw [mem_subtype] at hv ⊢
    obtain ⟨w, hw, h⟩ := hA v hv
    rw [onward_rest v.2] at h
    rwa [Option.some.inj h]
  rw [← h3]
  exact (sum_subtype_of_mem c h2).symm

omit [Fintype V] in
theorem prod_path (d : V → V → ℝ) (hl : l.Nodup) :
    (l.map fun v => (follow l v).elim 1 fun w => (d v w)⁻¹).prod = travel d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have h1 : (l.map fun v => (follow (a :: l) v).elim 1 fun w => (d v w)⁻¹) =
        l.map fun v => (follow l v).elim 1 fun w => (d v w)⁻¹ :=
      List.map_congr_left fun v hv => by
        rw [follow, ite_eq_right (fun h' : v = a => ha (h' ▸ hv))]
    rw [List.map_cons, List.prod_cons, h1, ih hl, follow, ite_eq_left rfl]
    match l with
    | [] => simp [travel]
    | b :: l => simp [travel]

/-- The weight of a path and the circles of the other marks. -/
theorem weight_onward (d : V → V → ℝ) (hl : l.Nodup) : weight d (onward l τ) univ =
    travel d l * ∏ v : {v // v ∉ l}, (d v (τ v))⁻¹ := by
  have h1 (v : V) : edge d (onward l τ) univ v = (onward l τ v).elim 1 fun w => (d v w)⁻¹ := by
    rw [edge]
    rcases onward l τ v with _ | w <;> simp
  have h2 : ∏ v with v ∈ l, edge d (onward l τ) univ v = travel d l := by
    rw [← prod_path d hl, ← List.prod_toFinset _ hl]
    refine prod_congr (by ext; simp) fun v hv => ?_
    rw [h1, onward_path (List.mem_toFinset.mp hv)]
  rw [weight, ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ l), h2]
  congr 1
  rw [← prod_subtype_eq_prod_filter]
  refine prod_congr (by ext; simp) fun v _ => ?_
  rw [h1, onward_rest v.2]
  rfl

variable {w : V → ℕ} {a b g : ℕ}

/-- A path which misses a mark. -/
theorem open_sum (ha : 1 ≤ a) (hw : ∀ v, a ≤ w v ∧ w v ≤ b) (hab : a ≤ b) (hg : 2 * b ≤ g)
    (hl : l.Nodup) (h0 : l ≠ []) (hτ : ∀ v, τ v ≠ v) {v₀ : V} (hv₀ : v₀ ∉ l) (r : V) (x : Cell) :
    shares g w r * ∑ z ∈ spots g w r x, (if Apart z ∧ Quiet τ (fun v => colour g z v.val) then
      travel (dist (side g) z) l * ∏ v : {v // v ∉ l}, (dist (side g) z v (τ v))⁻¹ else 0) ≤
      trees V * loss a b := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil l h0
  have hne : ∀ i, onward l τ i ≠ some i := fun i h => by
    by_cases hi : i ∈ l
    · rw [onward_path hi] at h
      exact follow_ne hl i h
    · rw [onward_rest hi] at h
      exact hτ ⟨i, hi⟩ (Subtype.ext (Option.some.inj h))
  have hn : ¬ Tight (onward l τ) univ := fun ht => by
    have h1 := ht.2 u (mem_univ _) v₀ (mem_univ _)
    have h2 : u ∈ l ↔ v₀ ∈ l := by
      clear hu hv₀
      induction h1 with
      | rel a b hab => exact onward_side hab
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    exact hv₀ (h2.mp hu)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (shares_nonneg _ _ _))
    ((side_sum ha hw hab hg hne r x).2 hn)
  split_ifs with h
  · rw [side_weight, ite_eq_left (good_of_neutral le_rfl one_ne_zero h.1.injective
      (onward_neutral hl h.2)), weight_onward _ hl]
  · exact side_weight_nonneg _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
