module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge.Weight

/-! Keep the direct probe edge with coefficient one. Any other choice
of its partner consumes one old leg and pairs the other probe with an
old leg, so its cost contains two factors of r. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {v : I → ℝ} {hv : 0 ≤ v} {a b : I → ℝ} {r : ℝ}
    {P N : List (Bool × I)} {S : Set I} {i j : Bool × I}

/-- A new negative probe has a separate weight even if its site
already occurs in the old negative list. -/
theorem Frame.new_negative (h : Frame g v hv a b r P N S)
    (hj : j.2 ∈ S) {L : List (Bool × I)} (hl : L ⊆ N) :
    physical g v P (j::L) ≤ mass g v * (P.length.factorial:ℝ) * load a b P L * r := by
  let X := P.map fun x => (x,a x.2)
  let Y := L.map fun y => (y,b y.2)
  have hx (x) (hx : x ∈ X) : x.1 ∈ P ∧ x.2 = a x.1.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨hi,rfl⟩
  have hy (y) (hy : y ∈ Y) : y.1 ∈ N ∧ y.2 = b y.1.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact ⟨hl hi,rfl⟩
  have hp (x) (h₁ : x ∈ X) : 0 ≤ x.2 := (h.ha _).trans_eq (hx x h₁).2.symm
  have hn (y) (h₂ : y ∈ (j,r)::Y) : 0 ≤ y.2 := by
    rcases List.mem_cons.mp h₂ with rfl | h₂
    · exact h.hr
    exact (h.hb _).trans_eq (hy y h₂).2.symm
  have hxy (x) (h₁ : x ∈ X) (y) (h₂ : y ∈ (j,r)::Y) :
      response (double g v hv) 1 x.1 y.1 ≤ x.2 * y.2 := by
    rw [(hx x h₁).2]
    rcases List.mem_cons.mp h₂ with rfl | h₂
    · exact h.source _ (hx x h₁).1 j hj
    rw [(hy y h₂).2]
    exact h.old _ (hx x h₁).1 _ (hy y h₂).1
  have H := tagged g hv X ((j,r)::Y) hp hn hxy
  simp only [X,Y,List.map_cons,List.map_map,Function.comp_def,List.map_id',
    List.prod_cons,List.length_map] at H
  exact H.trans_eq (by unfold load; ring)

/-- The first probe can hit any old negative occurrence. The marked
sum uses the full multiplicity at that site. -/
theorem Frame.one (h : Frame g v hv a b r P N S) (hi : i.2 ∈ S) (hj : j.2 ∈ S) :
    physical g v (i::P) (j::N) ≤ response (double g v hv) 1 i j * physical g v P N +
      mass g v * ((P.length+N.length+1).factorial:ℝ) * load a b P N * r^2 := by
  have H := remove g hv i P (j::N)
  rw [Removal.mark_cons] at H
  let T := mass g v * (P.length.factorial:ℝ) * load a b P N * r^2
  refine H.trans (add_le_add le_rfl ((Finset.sum_le_sum
    (s := Finset.univ) (g := fun _ : Fin N.length => T) ?_).trans ?_))
  · intro m _
    have hm := h.new_negative hj (List.eraseIdx_subset (l := N) (k := m.val))
    refine (mul_le_mul (h.target i hi _ (N.get_mem m)) hm
      (physical_nonneg g hv _ _) (mul_nonneg h.hr (h.hb _))).trans_eq ?_
    unfold T
    rw [← load_erase a b P N m]
    ring
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hc : (N.length:ℝ) * (P.length.factorial:ℝ) ≤
        ((P.length+N.length+1).factorial:ℝ) := by
      rw [Nat.factorial_succ]
      exact_mod_cast Nat.mul_le_mul (by omega : N.length ≤ P.length + N.length + 1)
        (Nat.factorial_le (Nat.le_add_right _ _))
    unfold T
    rw [← mul_assoc,← mul_assoc,mul_left_comm _ (mass g v)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (mass_pos g v).le) h.load_nonneg) (sq_nonneg r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
