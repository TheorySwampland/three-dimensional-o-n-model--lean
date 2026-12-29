module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Extension

/-! A perturbation of a linear transfer with zero ordinary
coefficient raises the order of contact by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Shift

open Center Reference.Action Reference.Action.Series MvPowerSeries Finset

variable {ι : Type} [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {x y z w : Series ι E}

def piece (T : Module.End (MvPowerSeries ι ℝ) (Series ι E)) (d : ι →₀ ℕ) :
    Module.End ℝ E where
  toFun u := term d (T (embed u))
  map_add' u v := by
    have he : (embed (u+v) : Series ι E) = embed u + embed v := by
      apply Series.ext
      intro a
      rw [term_embed,map_add,term_embed,term_embed]
      split <;> simp
    rw [he,map_add,map_add]
  map_smul' c u := by
    have he : (embed (c • u) : Series ι E) = (C c : MvPowerSeries ι ℝ) • embed u := by
      apply Series.ext
      intro a
      rw [term_embed,term_C,term_embed]
      split <;> simp
    rw [he,map_smul,term_C,RingHom.id_apply]

theorem expansion [Fintype ι] (T : Module.End (MvPowerSeries ι ℝ) (Series ι E))
    (x : Series ι E) (d : ι →₀ ℕ) :
    term d (T x) = ∑ a ∈ antidiagonal d, piece T a.1 (term a.2 x) := by
  have ht : T = lift (piece T) := by
    apply lift_ext
    intro u
    apply Series.ext
    intro a
    rw [lift_embed]
    rfl
  exact (congrArg (fun A : Module.End (MvPowerSeries ι ℝ) (Series ι E) =>
    term d (A x)) ht).trans (lift_term _ _ _)

theorem gain [Fintype ι] {T : Module.End (MvPowerSeries ι ℝ) (Series ι E)}
    (ht : ∀ u, term 0 (T u) = 0) (h : Same n x y) :
    Same (n+1) (T x) (T y) := by
  intro d hd
  rw [expansion,expansion]
  refine sum_congr rfl fun a ha => ?_
  by_cases he : a.1 = 0
  · rw [he]
    exact (ht _).trans (ht _).symm
  have hw := congrArg Finsupp.degree (mem_antidiagonal.mp ha)
  rw [map_add] at hw
  have hp := (Finsupp.degree_eq_zero_iff _).not.mpr he
  rw [h a.2 (by omega)]

theorem product (f : E →ₗ[ℝ] ℝ) (hz : term 0 z = 0) (hw : Same (n+1) z w)
    (h : Same n x y) : Same (n+1) (evaluate f z • x) (evaluate f w • y) := by
  intro d hd
  rw [term_smul,term_smul]
  refine sum_congr rfl fun a ha => ?_
  have he := congrArg Finsupp.degree (mem_antidiagonal.mp ha)
  rw [map_add] at he
  rw [evaluate_coeff,evaluate_coeff,← hw a.1 (by omega)]
  by_cases hp : a.1 = 0
  · rw [hp,hz,map_zero,zero_smul,zero_smul]
  have hn := (Finsupp.degree_eq_zero_iff _).not.mpr hp
  rw [h a.2 (by omega)]

omit [DecidableEq ι] [Module ℝ E] in
theorem solve (H : (ι → Series ι E) → ι → Series ι E)
    (hs : ∀ n (v w : ι → Series ι E), (∀ i, Same n (v i) (w i)) →
      ∀ j, Same (n+1) (H v j) (H w j)) :
    ∃ v, H v = v := by
  let a (m : ℕ) := H^[m] 0
  have ha (m) : a (m+1) = H (a m) := Function.iterate_succ_apply' H m 0
  have he (n m : ℕ) (hm : n ≤ m) (i) : Same n (a n i) (a m i) := by
    induction n generalizing m i with
    | zero => exact fun d hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => rw [ha,ha m]; exact hs n _ _ (ih _ (by omega)) i
  let v (j : ι) : Series ι E := ofFn fun d => term d (a (d.degree+1) j)
  have hv (n i) : Same n (v i) (a n i) :=
    fun d hd => he (d.degree+1) n hd i d (Nat.lt_succ_self _)
  refine ⟨v,funext fun j => Series.ext fun d => ?_⟩
  have h := hs d.degree v _ (hv d.degree) j
  rw [← ha] at h
  exact h d (Nat.lt_succ_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Shift
end
