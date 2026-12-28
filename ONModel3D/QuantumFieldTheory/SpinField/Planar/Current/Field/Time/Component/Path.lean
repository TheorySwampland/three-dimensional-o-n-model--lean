module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Choice

/-! Start from an ordinary endpoint and follow its actual partner.
At a double center change orientation and continue along the remaining
strand. A physical end retains an independent comparison with the
complete zero-field row of exactly the visited labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

def path (x : V) (l : List V) : Option V → Module.End ℝ (Weight V)
  | none => toField R x l
  | some y => between R x l y

def Ends (x : V) (A B u v l : List V) : Option V → Prop
  | none => u = [] ∧ v = []
  | some y =>
    (u ++ v).Perm [y] ∧ 2 * A.length + 1 + u.length = 2 * B.length + v.length ∧
    between (erase R) x l y (partition (erase R)) ≤ row (erase R) A B (x :: u) v

private theorem prepend (x y : V) {A B u v l : List V} {z : Option V}
    (h : Ends R y A B u v l z) : Ends R x B (y :: A) v u (y :: l) z := by
  cases z with
  | none => exact ⟨h.2,h.1⟩
  | some z =>
    obtain ⟨hu,hc,ht⟩ := h
    refine ⟨List.perm_append_comm.trans hu,?_,?_⟩
    · simp only [List.length_cons]
      omega
    rw [between_cons]
    apply (line_mono (erase R) x y ht).trans
    rw [row_comm (erase R) A]
    refine (line_row (erase R) B A v (y :: u) x y).trans_eq ?_
    rw [row_comm (erase R) B A,row_comm (erase R) B (y :: A),row_double]

theorem follow (x : V) (X Y p n : List V) (L : Lens V) (hL : Monotone L) :
    ∃ (A B u v X' Y' p' n' l : List V) (z : Option V),
      X.Perm (A ++ X') ∧ Y.Perm (B ++ Y') ∧ p.Perm (u ++ p') ∧ n.Perm (v ++ n') ∧
      (A ++ B).Perm l ∧ Ends R x A B u v l z ∧
      fee R X Y (x :: p) n L ≤ fee R X' Y' p' n' (L.comp (path R x l z)) := by
  rcases choose R X Y p n x L hL with h|⟨y,n',hn,h⟩|⟨y,Y',hy,h⟩
  · exact ⟨[],[],[],[],X,Y,p,n,[],none,.refl _,.refl _,.refl _,.refl _,.refl _,
      ⟨rfl,rfl⟩,h⟩
  · refine ⟨[],[],[],[y],X,Y,p,n',[],some y,.refl _,.refl _,.refl _,hn,.refl _,
      ⟨.refl _,rfl,?_⟩,h⟩
    simpa only [row_empty,between_nil] using line_row (erase R) [] [] [] [] x y
  · have hlen : Y.length = Y'.length + 1 := hy.length_eq
    obtain ⟨B,A,v,u,Y'',X'',n',p',l,z,hb,ha,hv,hu,hl,hz,he⟩ :=
      follow y Y' X n p (L.comp (line R.base x y)) (hL.comp (line_mono R x y))
    refine ⟨A,y :: B,u,v,X'',Y'',p',n',y :: l,z,ha,hy.trans (hb.cons y),hu,hv,
      List.perm_middle.trans ((List.perm_append_comm.trans hl).cons y),prepend R x y hz,?_⟩
    rw [fee_comm R X Y'] at h
    rw [fee_comm R Y'' X''] at he
    refine h.trans (he.trans_eq ?_)
    cases z <;> rfl
termination_by X.length + Y.length
decreasing_by omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
