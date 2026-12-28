module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Label

/-! The alternating signed table dominates the specified ordered connections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average Trail

open Component (toField toField_nil toField_cons row row_comm row_empty row_double
  row_full endAt_row line_row value)

variable {V E : Type}

/-- Odd-numbered and even-numbered marks in the order along the path. -/
def signs : List V → List V × List V
  | [] => ([],[])
  | x :: l => (x :: (signs l).2, (signs l).1)

theorem signs_perm (l : List V) : ((signs l).1 ++ (signs l).2).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact .cons x (List.perm_append_comm.trans ih)

theorem signs_lengths (l : List V) :
    (signs l).1.length = (l.length + 1) / 2 ∧ (signs l).2.length = l.length / 2 := by
  induction l with
  | nil => simp [signs]
  | cons x l ih =>
    rw [signs,List.length_cons]
    change (signs l).2.length + 1 = (l.length + 1 + 1) / 2 ∧ _
    rw [ih.2,add_assoc,show (1:ℕ) + 1 = 2 by rfl,Nat.add_div_right _ (by decide)]
    exact ⟨rfl,ih.1⟩

theorem signs_odd {l : List V} (h : Odd l.length) :
    (signs l).1.length = (signs l).2.length + 1 := by
  rw [(signs_lengths _).1,(signs_lengths _).2]
  obtain ⟨k,hk⟩ := h
  omega

theorem signs_even {l : List V} (h : Even l.length) :
    (signs l).1.length = (signs l).2.length := by
  rw [(signs_lengths _).1,(signs_lengths _).2]
  obtain ⟨k,hk⟩ := h
  omega

theorem signs_map {ι : Type} (f : ι → V) (l : List ι) :
    signs (l.map f) = ((signs l).1.map f, (signs l).2.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,signs,ih]

variable [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

/-- After cutting, the fixed endpoint y carries one negative ordinary
leg. Each mark gets two legs of the same sign. -/
theorem site_row (y : V) (l : List V) :
    toField R y l (partition R) ≤ row R (signs l).1 (signs l).2 [] [y] := by
  induction l generalizing y with
  | nil =>
    rw [toField_nil,← row_empty R,row_comm R _ _ [] [y]]
    exact endAt_row R [] [] [] [] y
  | cons x l ih =>
    rw [toField_cons,line_symm R.base y x]
    have h := ih x
    rw [row_comm] at h
    refine (line_mono R x y h).trans ?_
    rw [signs,row_double]
    exact line_row R _ _ [x] [] x y

theorem field_row (x : V) (l : List V) :
    fromField R (x :: l) (partition R) ≤
      row R (signs (x :: l)).1 (signs (x :: l)).2 [] [] := by
  have h := site_row R x l
  rw [row_comm] at h
  rw [fromField_cons,signs,row_double]
  exact (endAt_mono R x h).trans (endAt_row R _ _ [x] [] x)

theorem site_value (y : V) (l : List V) :
    toField R y l (partition R) full / R.Z 1 ≤
      value R (signs l).1 (signs l).2 [] [y] := by
  rw [div_le_iff₀ (R.Z_pos 1),mul_comm,← row_full]
  exact site_row R y l full

theorem field_value {l : List V} (hl : l ≠ []) :
    fromField R l (partition R) full / R.Z 1 ≤
      value R (signs l).1 (signs l).2 [] [] := by
  rw [div_le_iff₀ (R.Z_pos 1),mul_comm,← row_full]
  cases l with
  | nil => exact (hl rfl).elim
  | cons x l => exact field_row R x l full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
