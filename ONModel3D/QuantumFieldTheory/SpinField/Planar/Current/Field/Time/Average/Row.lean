module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
import Mathlib.Tactic.Positivity

/-! A row with unordered ordinary endpoints. Select one component
and keep the separation condition on both lists of double charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average Trail Component
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {G : List V → Prop} {m : ℕ}
    {L O : List V} {c : ℝ} {z y : V}

def Hereditary (G : List V → Prop) : Prop :=
  ∀ {L A B}, G L → List.Perm L (A ++ B) → G A ∧ G B

def Row (R : Rotor V E) (G : List V → Prop) (O L : List V) (c : ℝ) : Prop :=
  G L ∧ ∃ X Y p n : List V, L.Perm (X ++ Y) ∧ O.Perm (p ++ n) ∧ c = value R X Y p n

def Piece (R : Rotor V E) (G : List V → Prop) (O L : List V) (c : ℝ) : Prop :=
  G L ∧ ∃ A B u v : List V, L.Perm (A ++ B) ∧ O.Perm (u ++ v) ∧ Group R A B u v c

def factor (m : ℕ) := price (2*m+2)

theorem factor_ge (m : ℕ) : 1 ≤ factor m := one_le_price _

omit [DecidableEq V] [Fintype V] [Fintype E] in
private theorem regroup {X Y A B X' Y' : List V} (h : L.Perm (X ++ Y))
    (hx : X.Perm (A ++ X')) (hy : Y.Perm (B ++ Y')) :
    L.Perm ((A ++ B) ++ (X' ++ Y')) := by
  refine (h.trans (hx.append hy)).trans ?_
  simpa only [List.append_assoc] using (List.perm_append_comm_assoc X' B Y').append_left A

theorem Row.peel (h : Row R G O L c) (hg : Hereditary G) (hm : L.length ≤ m)
    (ho : O.length ≤ 2) (hl : 0 < L.length + O.length)
    (w : Option V) (hw : ∀ x, w = some x → x ∈ O) :
    ∃ U V' : List V, O.Perm (U ++ V') ∧ (O ≠ [] → U ≠ []) ∧
      (∀ x, w = some x → x ∈ U) ∧ ∃ a, Fork (if O = [] then 1 else 0)
        (Piece R G U) (Row R G V') L a ∧ c ≤ factor m * a := by
  obtain ⟨hG,X,Y,p,n,hx,hp,rfl⟩ := h
  rw [hx.length_eq,List.length_append] at hm hl
  rw [hp.length_eq,List.length_append] at ho hl
  obtain ⟨A,B,u,v,X',Y',p',n',t,hA,hB,hu,hv,ht,hne,hw',hn,hg',he⟩ :=
    Component.split R X Y p n (by omega) w (fun x hh => hp.subset (hw x hh))
  have hh := regroup hx hA hB
  obtain ⟨h₁,h₂⟩ := hg hG hh
  have hr := value_nonneg R X' Y' p' n'
  refine ⟨u ++ v,p' ++ n',regroup hp hu hv,fun h => hne fun e =>
    h ((hp.trans (List.Perm.of_eq e)).eq_nil),hw',t * value R X' Y' p' n',
    ⟨_,_,t,_,hh,?_,⟨h₁,A,B,u,v,.refl _,.refl _,hg'⟩,
     ⟨h₂,X',Y',p',n',.refl _,.refl _,rfl⟩,hn,hr,le_rfl⟩,?_⟩
  · split
    · rename_i he'
      have hsize := (regroup hp hu hv).length_eq
      simp only [he',List.length_nil,List.length_append] at hsize
      rw [List.length_append]
      omega
    exact Nat.zero_le _
  · rw [mul_assoc] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hn hr))
    unfold factor price
    exact_mod_cast Nat.factorial_le (show size X Y p n + 1 ≤ 2*m+2+1 by unfold size; omega)

theorem Row.closed (h : Row R G [] L c) (hg : Hereditary G) (hm : L.length ≤ m)
    (hl : 0 < L.length) :
    ∃ a, Fork 1 (Piece R G []) (Row R G []) L a ∧ c ≤ factor m * a := by
  obtain ⟨U,T,hu,_,_,ht⟩ := h.peel hg hm (by simp) hl none (by simp)
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hu.nil_eq.symm
  exact ht

theorem Row.one (h : Row R G [y] L c) (hg : Hereditary G) (hm : L.length ≤ m) :
    ∃ a, Fork 0 (Piece R G [y]) (Row R G []) L a ∧ c ≤ factor m * a := by
  obtain ⟨U,T,hu,hne,_,ht⟩ := h.peel hg hm (by simp) (by simp) none (by simp)
  cases U with
  | nil => exact False.elim (hne (by simp) rfl)
  | cons x U =>
    obtain ⟨rfl,hh⟩ := List.cons.inj hu.singleton_eq
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hh.symm
    exact ht

theorem Row.two (h : Row R G [y,z] L c) (hg : Hereditary G) (hm : L.length ≤ m) :
    ∃ a, (Fork 0 (Piece R G [y,z]) (Row R G []) L a ∨
      Fork 0 (Piece R G [y]) (Row R G [z]) L a) ∧ c ≤ factor m * a := by
  obtain ⟨U,T,hu,hne,hy,a,ht,he⟩ := h.peel hg hm (by simp) (by simp)
    (some y) (by simp)
  refine ⟨a,?_,he⟩
  cases T with
  | nil =>
    rw [List.append_nil] at hu
    left
    obtain ⟨A,B,s,t,hp,hd,⟨hg',X,Y,p,n,hx,hq,hg''⟩,hr,ha,hb,hc⟩ := ht
    exact ⟨A,B,s,t,hp,hd,⟨hg',X,Y,p,n,hx,hu.trans hq,hg''⟩,hr,ha,hb,hc⟩
  | cons v T =>
    right
    have hn := hu.length_eq
    simp only [List.length_cons,List.length_nil,List.length_append] at hn
    have hpos : 0 < U.length := List.length_pos_iff.mpr (hne (by simp))
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show U.length = 1 by omega)
    have hx : y = x := List.mem_singleton.mp (hy y rfl)
    subst x
    have hz : [z] = v :: T := (List.Perm.cons_inv hu).singleton_eq
    rw [← hz] at ht
    exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
