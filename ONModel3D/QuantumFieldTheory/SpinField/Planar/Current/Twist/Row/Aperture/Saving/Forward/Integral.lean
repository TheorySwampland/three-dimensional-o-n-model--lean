module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Sum

/-! Integrate the ordered exchange before selecting any negative partner.
Each term then factors into two independent readings, so both positive
labels can be restored in each copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open MeasureTheory NonGaussian Bridge
open Label.Moment (bundle)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (D : I → Prop) (x y : I) {U V : I × I}
    {T A B L N : List I} {C c : ℝ}

theorem measurable_term (A B : List I) (z : I × I) :
    Measurable fun p => term g A B z p :=
  measurable_read g _ _

theorem measurable_issue (T A B : List I) (i z w : I × I) :
    Measurable fun r : (I → ℝ) × (I → ℝ) => issue g T A B i z w r.1 r.2 :=
  ((measurable_term g _ _ z).comp measurable_fst).mul
    ((measurable_term g _ _ w).comp measurable_snd)

theorem measurable_joint (U V z w : I × I) :
    Measurable fun r : (I → ℝ) × (I → ℝ) =>
      read g (r.1*r.2) (pair z + pair w) (pair U + pair V) :=
  (measurable_read g _ _).comp (measurable_fst.mul measurable_snd)

def restored (A B : List I) :=
  two g D (x,x) 1 (fun z _ p => term g A B z p)

theorem factor (T A B : List I) (i : I × I) :
    inner g D x y (issue g T A B i) =
      restored g D x [i.1,i.2] T * restored g D y A (i.1::i.2::B) := by
  let H := restored g D y A (i.1::i.2::B)
  have he (z : I × I) (p : I → ℝ) :
      two g D (y,y) 1 (fun w _ q => issue g T A B i z w p q) =
        H * term g [i.1,i.2] T z p := by
    rw [mul_comm]
    exact two_scale g D 1 (y,y) (F := fun w _ q => term g A (i.1::i.2::B) w q)
      (fun w => (measurable_term g _ _ w).comp measurable_snd) _
  rw [inner,mul_comm]
  simp_rw [he]
  exact two_scale g D 1 (x,x) (F := fun z _ p => term g [i.1,i.2] T z p)
    (fun z => (measurable_term g _ _ z).comp measurable_snd) H

theorem restored_le (A B : List I) :
    restored g D x A B ≤ ENNReal.ofReal (kernel g 1 (output (x,x) A B)) := by
  rw [← term_one]
  exact two_restore_le g zero_le_one D (x,x) _ _

theorem issue_le (h : Cost g x y T A B L C) {i : I × I} (hi : i ∈ choices L) :
    inner g D x y (issue g T A B i) ≤ ENNReal.ofReal C := by
  obtain ⟨R,hR⟩ := choice_perm hi
  rw [factor]
  refine (mul_le_mul' (restored_le g D x _ _) (restored_le g D y _ _)).trans ?_
  rw [← ENNReal.ofReal_mul (nonneg g _ _)]
  exact ENNReal.ofReal_le_ofReal (h _ _ R hR)

theorem bound (h : Layout D (ends U V) A B L N) (hc : 0 < c)
    (hl : Lower g D A B c) (hp : Cost g x y (ends U V) A B L C) :
    forward g D x y U V ≤ ENNReal.ofReal
      (((L.length * (L.length-1) : ℕ):ℝ) * C / c) := by
  let J := Fin (choices L).length
  let F (j : J) := issue g (ends U V) A B ((choices L).get j)
  have hf : ∀ j : J, ∀ z w, Measurable fun r : (I → ℝ) × (I → ℝ) => F j z w r.1 r.2 :=
    fun _ => measurable_issue g _ _ _ _
  rw [ENNReal.ofReal_div_of_pos hc]
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hc).ne') (.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm,forward,← inner_scale g D x y (F := fun z w p q =>
    read g (p*q) (pair z + pair w) (pair U + pair V)) (measurable_joint g U V)]
  refine le_trans (b := inner g D x y (fun z w p q => ∑ j : J, F j z w p q)) ?_ ?_
  · exact inner_mono g fun _ _ hz hw _ hp _ hq => pointwise g h hl hz hw hp hq
  rw [inner_finset g D x y Finset.univ F (fun j _ => hf j)]
  refine (Finset.sum_le_sum (fun j _ =>
    issue_le g D x y hp ((choices L).get_mem j))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card J = (choices L).length
    from Fintype.card_fin _,choice_count,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

theorem ordinary {a b : I} {d M N : ℝ} (ht : External D (ends U V))
    (ha : ¬ D a) (hb : ¬ D b) (hc : 0 < c) (hd : 0 < d)
    (hbg : ∀ p, Kept D 1 p → c ≤ response g p a b)
    (hx : Root g x a b (ends U V) d M N) (hy : Root g y a b (ends U V) d M N) :
    forward g D x y U V ≤ ENNReal.ofReal (20 * (M * (3 * (M * N) / d)) / c) := by
  simpa only [ends,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceMul,Nat.cast_ofNat] using bound g D x y (ordinary_layout ht ha hb) hc
      (single_lower g hb ha hbg) (ordinary_cost hd rfl hx hy)

theorem one {a b u v : I} (ha : ¬ D a) (hb : ¬ D b) (hu : ¬ D u) (hv : ¬ D v)
    (hc : 0 < c) (hbg : ∀ p, Kept D 1 p → c ≤ response g p b a)
    (hp : Cost g x y [a,a,u,v] [b] [a] [a,b,u,v] C) :
    forward g D x y (a,a) (u,v) ≤ ENNReal.ofReal (12*C / c) := by
  simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,
    Nat.cast_ofNat] using bound g D x y (one_layout ha hb hu hv) hc (single_lower g ha hb hbg) hp

theorem double {a b u v : I} (ha : ¬ D a) (hb : ¬ D b) (hu : ¬ D u) (hv : ¬ D v)
    (hc : 0 < c) (h₁ : ∀ p, Kept D 1 p → c ≤ response g p b a)
    (h₂ : ∀ p, Kept D 1 p → c ≤ response g p v u)
    (hx : response g 1 u a ≤ c/2) (hy : response g 1 b v ≤ c/2)
    (hp : Cost g x y [a,a,u,u] [b,v] [a,u] [a,b,u,v] C) :
    forward g D x y (a,a) (u,u) ≤ ENNReal.ofReal (12*C / (c^2/2)) := by
  have he := two_lower g hc (single_lower g ha hb h₁) (single_lower g hu hv h₂) hx hy
  simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,
    Nat.cast_ofNat] using bound g D x y (two_layout ha hb hu hv) (by positivity) he hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
