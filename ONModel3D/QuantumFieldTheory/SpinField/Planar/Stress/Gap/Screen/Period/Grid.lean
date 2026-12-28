module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Column

/-! # Reindexing the two faces and the interior and seam bonds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid

open StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal)


variable {L : ℕ} [NeZero L]

private theorem restricted {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (F : α → ℝ) : (∑ x, if P x then F x else 0) = ∑ x : Subtype P, F x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := P) (by simp) F

theorem bottom_sum (hL : 2 ≤ L) (F : ↥(Current.standardCylinder (L - 1)) → ℝ) :
    (∑ x : ↥(Current.standardCylinder (L - 1)), if x.val 0 = -((L - 1 : ℕ) : ℤ) then F x else 0) =
      ∑ z : B L, F (bottom hL z).val := by
  rw [restricted (fun x : ↥(Current.standardCylinder (L - 1)) => x.val 0 = -((L - 1 : ℕ) : ℤ)) F]
  exact ((bottom hL).sum_comp (fun x => F x.val)).symm

theorem top_sum (hL : 2 ≤ L) (F : ↥(Current.standardCylinder (L - 1)) → ℝ) :
    (∑ x : ↥(Current.standardCylinder (L - 1)), if x.val 0 = ((L - 1 : ℕ) : ℤ) then F x else 0) =
      ∑ z : B L, F (top hL z).val := by
  rw [restricted (fun x : ↥(Current.standardCylinder (L - 1)) => x.val 0 = ((L - 1 : ℕ) : ℤ)) F]
  exact ((top hL).sum_comp (fun x => F x.val)).symm

private abbrev innerEdge (e : Edge L (B L) (H L)) :=
  (start (u L) e).1 ≠ 0 ∧ (stop (v L) e).1 ≠ 0

private theorem vertical_seam (hL : 2 ≤ L) (F : Edge L (B L) (H L) → ℝ) (z : B L) :
    (∑ t : Time L, if innerEdge (t, Sum.inl z) then 0 else F (t, Sum.inl z)) =
      F (0, Sum.inl z) + F (-1, Sum.inl z) := by
  have ht (t : Time L) :
      (if innerEdge (t, Sum.inl z) then 0 else F (t, Sum.inl z)) =
        (if t = 0 then F (t, Sum.inl z) else 0) +
        (if t = -1 then F (t, Sum.inl z) else 0) := by
    by_cases h : t = 0
    · subst t
      have hz : ¬innerEdge (L := L) (0, Sum.inl z) := fun u => u.1 rfl
      rw [ite_eq_right hz, ite_eq_left rfl, ite_eq_right (neg_ne_zero.mpr (one_ne hL)).symm,
        add_zero]
    by_cases h' : t = -1
    · subst t
      have hz : ¬innerEdge (L := L) (-1, Sum.inl z) := fun u => u.2 (neg_add_cancel _)
      rw [ite_eq_right hz, ite_eq_right h, ite_eq_left rfl, zero_add]
    have hu : t + 1 ≠ 0 := fun h₀ => h' (eq_neg_of_add_eq_zero_left h₀)
    have hz : innerEdge (L := L) (t, Sum.inl z) := ⟨h, hu⟩
    rw [ite_eq_left hz, ite_eq_right h, ite_eq_right h', add_zero]
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp

private theorem horizontal_seam (F : Edge L (B L) (H L) → ℝ) (e : H L) :
    (∑ t : Time L, if innerEdge (t, Sum.inr e) then 0 else F (t, Sum.inr e)) =
      F (0, Sum.inr e) := by
  simp [innerEdge, start, stop]

theorem edges_sum (hL : 2 ≤ L) (F : Edge L (B L) (H L) → ℝ) :
    (∑ e, F e) =
      (∑ e : insideEdge L, F e.val) + (∑ z : B L, F (0, Sum.inl z)) +
        (∑ z : B L, F (-1, Sum.inl z)) + ∑ e : H L, F (0, Sum.inr e) := by
  have he : (∑ e, F e) = (∑ e : insideEdge L, F e.val) +
      ∑ e, if innerEdge e then 0 else F e := by
    rw [← restricted innerEdge F, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split <;> simp
  rw [he, Fintype.sum_prod_type (f := fun e => if innerEdge e then 0 else F e)]
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun (t : Time L) (e : H L) =>
      if innerEdge (t, Sum.inr e) then 0 else F (t, Sum.inr e))]
  simp_rw [vertical_seam hL F, horizontal_seam F]
  rw [Finset.sum_add_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid
end
