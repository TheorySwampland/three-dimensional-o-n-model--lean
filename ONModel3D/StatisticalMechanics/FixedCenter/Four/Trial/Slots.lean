module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Early

/-! Sum over attempts and the two parts of the last pass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

def slots (T : Type) [Fintype T] (R m : ℕ) :
    ((Slot T R ⊕ Vertex T) × Fin (m+1)) ≃ Index T R m where
  toFun a := Sum.elim (fun i => start i a.2)
    (fun v => last (Fintype.equivFin (Vertex T) v) a.2) a.1
  invFun j := (Sum.elim Sum.inl (fun v => Sum.inr (vertex v)) (ofLex (ofLex j).1), (ofLex j).2)
  left_inv := by
    rintro ⟨i|v,k⟩
    · rfl
    · simp [last, Sum.inrₗ,vertex]
  right_inv := by
    intro j
    rcases Test.Valid.split_index j with ⟨i,k,rfl⟩|⟨u,k,rfl⟩
    · rfl
    · simp [last,Sum.inrₗ,vertex]

omit [DecidableEq C] [DecidableEq T] in
theorem total_slots (f : Index T R m → ℝ) :
    ∑ d, f d =
    (∑ i : Slot T R, ∑ k, f (start i k)) +
    ((∑ x, ∑ k, f (last (Fintype.equivFin (Vertex T) (.inl x)) k)) +
      (∑ x, ∑ k, f (last (Fintype.equivFin (Vertex T) (.inr x)) k))) := by
  rw [← Equiv.sum_comp (slots T R m) f, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

namespace Field

variable (B : Field V)

def net (D : Data (Vertex T) C) (ω : Tape T R) (d : Index T R m) :=
  B.current D ω d - 1/4 * B.power D ω d

theorem first_only (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (r : Row T R) :
    ∑ k, B.net D ω (toLex (r,k)) ≤ B.net D ω (toLex (r,0)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun k hk => ?_)
  have he := Finset.ne_of_mem_erase hk
  exact sub_nonpos.mpr <| B.empty_le hV hD fun _ h =>
    he (V.axes.injective (congrArg Prod.snd h).symm)

theorem main_nonpos (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) (x : T) :
    ∑ k, B.net D ω (last (Fintype.equivFin (Vertex T) (.inl x)) k) ≤ 0 := by
  refine Finset.sum_nonpos fun k _ => sub_nonpos.mpr (B.empty_le hV hD fun y he => ?_)
  have hu := congrArg Prod.fst he
  simp [Test.axis,vertex] at hu

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
