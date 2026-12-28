module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Selection

/-! Starting from a specified ordinary label avoids cycles. If
another physical endpoint is reached, retain the field-free chain in
its actual order. Otherwise keep the single field end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem ordinary (x : V) (X Y p n : List V) {z : Option V}
    (hz : ∀ y, z = some y → y = x) : Selected R X Y (x :: p) n z := by
  obtain ⟨A,B,u,v,X',Y',p',n',l,t,hx,hy,hp,hn,hl,ht,he⟩ :=
    follow R x X Y p n (initial R) (initial_mono R)
  have hz' : ∀ y, z = some y → y ∈ (x :: u) ++ v := by
    intro y h
    rw [hz y h]
    exact List.mem_cons_self
  have hpos : 0 < A.length + B.length + (x :: u).length + v.length := by
    rw [List.length_cons]
    omega
  cases t with
  | none =>
    refine ⟨A,B,x :: u,v,X',Y',p',n',_,hx,hy,hp.cons x,hn,hpos,fun _ => by simp,hz',
      terminal_nonneg R (field_mono R x l),.inr (.inr (.inl ⟨x,l,?_,hl,rfl⟩)),?_⟩
    · obtain ⟨rfl,rfl⟩ := ht
      exact .refl _
    · exact he.trans (terminal R X' Y' p' n' (field_mono R x l))
  | some y =>
    refine ⟨A,B,x :: u,v,X',Y',p',n',_,hx,hy,hp.cons x,hn,hpos,fun _ => by simp,hz',
      terminal_nonneg (erase R) (between_mono (erase R) x l y),
      .inr (.inl ⟨x,y,l,ht.1.cons x,hl,rfl⟩),?_⟩
    exact he.trans ((terminal R X' Y' p' n' (between_mono R x l y)).trans
      (mul_le_mul_of_nonneg_right (erase_le R x l y) (value_nonneg R X' Y' p' n')))

/-- The selected component can be required to contain any given ordinary label. -/
theorem specified (X Y p n : List V) (x : V) (hx : x ∈ p ++ n) :
    Selected R X Y p n (some x) := by
  rcases List.mem_append.mp hx with h|h
  · exact selected_perm R (.refl _) (.refl _) (List.perm_cons_erase h) (.refl _)
      (ordinary R x X Y _ n fun _ he => (Option.some.inj he).symm)
  · exact selected_comm R (selected_perm R (.refl _) (.refl _) (List.perm_cons_erase h) (.refl _)
      (ordinary R x Y X _ p fun _ he => (Option.some.inj he).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
