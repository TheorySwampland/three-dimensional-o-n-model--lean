module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Selection

/-! A component starting at a double charge either closes at the
second occurrence of that label or has two genuine field ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

private theorem arms (x : V) (X Y l : List V) :
    ∃ (A B X' Y' k : List V), X.Perm (A ++ X') ∧ Y.Perm (B ++ Y') ∧
      (A ++ B).Perm k ∧ fee R X Y [x] [] ((initial R).comp (toField R x l)) ≤
        fee R X' Y' [] [] (((initial R).comp (toField R x l)).comp (toField R x k)) := by
  obtain ⟨A,B,u,v,X',Y',p',n',k,z,hx,hy,hp,hn,hl,ht,he⟩ :=
    follow R x X Y [] [] ((initial R).comp (toField R x l))
      ((initial_mono R).comp (field_mono R x l))
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hp.nil_eq.symm
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hn.nil_eq.symm
  cases z with
  | none => exact ⟨A,B,X',Y',k,hx,hy,hl,he⟩
  | some z => exact False.elim (List.not_perm_nil_cons z [] ht.1)

private theorem two_fields (x : V) (X Y A B X' Y' l : List V)
    (hx : X.Perm (A ++ X')) (hy : Y.Perm (B ++ Y')) (hl : (A ++ B).Perm l)
    (h : fee R (x :: X) Y [] [] (initial R) ≤
      fee R X' Y' [x] [] ((initial R).comp (toField R x l))) :
    Selected R (x :: X) Y [] [] none := by
  obtain ⟨C,D,K,T,k,hc,hd,hk,he⟩ := arms R x X' Y' l
  obtain ⟨y,t,ht,hf⟩ := join R x l k
  let f := (endAt R y).comp (toField R y t)
  have hm : Monotone f := (endAt_mono R y).comp (field_mono R y t)
  have hu : ((initial R).comp (toField R x l)).comp (toField R x k) = (initial R).comp f := by
    ext F
    simp only [LinearMap.comp_apply,hf,f]
  rw [hu] at he
  refine ⟨x :: (A ++ C),B ++ D,[],[],K,T,[],[],_,?_,?_,.refl _,.refl _,?_,by simp,by simp,
    terminal_nonneg R hm,.inr (.inr (.inr ⟨rfl,y,t,?_,rfl⟩)),
    h.trans (he.trans (terminal R K T [] [] hm))⟩
  · exact (by simpa only [List.append_assoc] using hx.trans (hc.append_left A) :
      X.Perm ((A ++ C) ++ K)).cons x
  · simpa only [List.append_assoc] using hy.trans (hd.append_left B)
  · simp only [List.length_cons,List.length_nil]
    omega
  · refine List.Perm.trans ?_ ht
    refine List.Perm.cons x (List.Perm.trans ?_ (hl.append hk))
    change ((A ++ C) ++ (B ++ D)).Perm ((A ++ B) ++ (C ++ D))
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc C B D).append_left A

theorem center (x : V) (X Y : List V) : Selected R (x :: X) Y [] [] none := by
  obtain ⟨A,B,u,v,X',Y',p',n',l,t,hx,hy,hp,hn,hl,ht,he⟩ :=
    follow R x X Y [x] [] (initial R) (initial_mono R)
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hn.nil_eq.symm
  rw [← fee_double R x X Y [] []] at he
  cases t with
  | none =>
    obtain ⟨rfl,_⟩ := ht
    have h : p' = [x] := hp.symm.eq_singleton
    subst p'
    exact two_fields R x X Y A B X' Y' l hx hy hl he
  | some y =>
    obtain ⟨hu,hb,hr⟩ := ht
    have h : u = [y] := by simpa using hu
    subst u
    obtain ⟨rfl,rfl⟩ := List.cons.inj hp.singleton_eq
    refine ⟨x :: A,B,[],[],X',Y',[],[],_,hx.cons x,hy,.refl _,.refl _,?_,by simp,by simp,
      value_nonneg (erase R) (x :: A) B [] [],.inl ⟨rfl,?_,rfl⟩,?_⟩
    · simp only [List.length_cons,List.length_nil]
      omega
    · simp only [List.length_cons,List.length_nil] at hb ⊢
      omega
    refine he.trans ((terminal R X' Y' [] [] (between_mono R x l x)).trans
      (mul_le_mul_of_nonneg_right ?_ (value_nonneg R X' Y' [] [])))
    refine (erase_le R x l x).trans ((initial_mono (erase R) hr).trans_eq ?_)
    rw [← row_double,initial_apply,row_full,mul_div_cancel_left₀ _ ((erase R).Z_pos 1).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
