module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Join

/-! Evaluate the complete residual moment only after the selected
component is finished. Changing the orientation of the whole row or
permuting one list preserves the choice of a specified endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

/-- Evaluate a path operator at full radius with the original normalization. -/
def initial : Lens V where
  toFun F := F full / R.Z 1
  map_add' _ _ := by rw [ContinuousMap.add_apply,add_div]
  map_smul' _ _ := by
    simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

omit [DecidableEq V] in
theorem initial_apply (F : Weight V) : initial R F = F full / R.Z 1 := rfl

omit [DecidableEq V] in
theorem initial_mono : Monotone (initial R) :=
  fun _ _ hf => div_le_div_of_nonneg_right (hf full) (R.Z_pos 1).le

omit [DecidableEq V] in
theorem terminal_nonneg {f : Module.End ℝ (Weight V)} (hf : Monotone f) :
    0 ≤ initial R (f (partition R)) :=
  (map_zero (initial R)).ge.trans (initial_mono R
    ((map_zero f).ge.trans (hf (partition_nonneg R))))

theorem fee_initial (X Y p n : List V) :
    fee R X Y p n (initial R) = value R X Y p n / price (size X Y p n) := by
  rw [fee,initial_apply,row_full,mul_div_cancel_left₀ _ (R.Z_pos 1).ne']

theorem terminal (X Y p n : List V) {f : Module.End ℝ (Weight V)} (hf : Monotone f) :
    fee R X Y p n ((initial R).comp f) ≤ initial R (f (partition R)) * value R X Y p n := by
  rw [fee,div_le_iff₀ (price_pos _),LinearMap.comp_apply]
  refine (initial_mono R (hf (row_upper R X Y p n))).trans ?_
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  exact le_mul_of_one_le_right (mul_nonneg (terminal_nonneg R hf) (value_nonneg R X Y p n))
    (one_le_price _)

def Selected (X Y p n : List V) (z : Option V) : Prop :=
  ∃ (A B u v X' Y' p' n' : List V) (c : ℝ),
    X.Perm (A ++ X') ∧ Y.Perm (B ++ Y') ∧ p.Perm (u ++ p') ∧ n.Perm (v ++ n') ∧
    0 < A.length + B.length + u.length + v.length ∧
    (p ++ n ≠ [] → u ++ v ≠ []) ∧ (∀ x, z = some x → x ∈ u ++ v) ∧
    0 ≤ c ∧ Group R A B u v c ∧ fee R X Y p n (initial R) ≤ c * value R X' Y' p' n'

theorem group_comm {A B u v : List V} {c : ℝ}
    (h : Group R A B u v c) : Group R B A v u c := by
  rcases h with ⟨he,ha,hc⟩|⟨x,y,l,hu,hl,hc⟩|⟨x,l,hu,hl,hc⟩|⟨he,x,l,hl,hc⟩
  · exact Or.inl ⟨(List.perm_append_comm.trans (List.Perm.of_eq he)).eq_nil,ha.symm,
      hc.trans (value_comm ..)⟩
  · exact Or.inr (Or.inl ⟨x,y,l,List.perm_append_comm.trans hu,
      List.perm_append_comm.trans hl,hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x,l,List.perm_append_comm.trans hu,
      List.perm_append_comm.trans hl,hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(List.perm_append_comm.trans (List.Perm.of_eq he)).eq_nil,
      x,l,List.perm_append_comm.trans hl,hc⟩))

theorem selected_comm {X Y p n : List V} {z : Option V}
    (h : Selected R X Y p n z) : Selected R Y X n p z := by
  obtain ⟨A,B,u,v,X',Y',p',n',c,hx,hy,hp,hn,he,ho,hz,hc,hg,ht⟩ := h
  refine ⟨B,A,v,u,Y',X',n',p',c,hy,hx,hn,hp,by omega,?_,?_,hc,group_comm R hg,?_⟩
  · intro h₁ h₂
    exact ho (fun h => h₁ ((List.perm_append_comm.trans (List.Perm.of_eq h)).eq_nil))
      (List.perm_append_comm.trans (List.Perm.of_eq h₂)).eq_nil
  · exact fun x hx => List.perm_append_comm.subset (hz x hx)
  · rw [fee_comm,value_comm]
    exact ht

theorem selected_perm {X Y p n X' Y' p' n' : List V} {z : Option V}
    (hx : X.Perm X') (hy : Y.Perm Y') (hp : p.Perm p') (hn : n.Perm n')
    (h : Selected R X' Y' p' n' z) : Selected R X Y p n z := by
  obtain ⟨A,B,u,v,K,L,t,s,c,ha,hb,hu,hv,he,ho,hz,hc,hg,ht⟩ := h
  exact ⟨A,B,u,v,K,L,t,s,c,hx.trans ha,hy.trans hb,hp.trans hu,hn.trans hv,he,
    fun h₁ => ho fun h₂ => h₁ ((hp.append hn).trans (List.Perm.of_eq h₂)).eq_nil,
    hz,hc,hg,(fee_perm R hx hy hp hn _).le.trans ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
