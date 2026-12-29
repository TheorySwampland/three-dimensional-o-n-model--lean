module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Constant

/-! Solve the positive-order recursion in the common vector space of
test coefficients. Stabilization takes place separately at each degree,
without a Banach norm uniform over the orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series

variable {ι E V : Type*} [AddCommGroup E] [AddCommGroup V]
    {x y z u v : Series ι E} {n : ℕ}

def Same (n : ℕ) (x y : Series ι E) : Prop :=
  ∀ d : ι →₀ ℕ, d.degree < n → term d x = term d y

abbrev Flat (x : Series ι E) := Same 2 x 0

theorem same_refl (n : ℕ) (x : Series ι E) : Same n x x := fun _ _ => rfl

theorem Same.symm (h : Same n x y) : Same n y x := fun d hd => (h d hd).symm

theorem Same.trans (h : Same n x y) (h' : Same n y z) : Same n x z :=
  fun d hd => (h d hd).trans (h' d hd)

theorem Same.add (h : Same n x y) (h' : Same n u v) : Same n (x+u) (y+v) :=
  fun d hd => by rw [map_add,map_add,h d hd,h' d hd]

theorem Same.sub (h : Same n x y) (h' : Same n u v) : Same n (x-u) (y-v) :=
  fun d hd => by rw [map_sub,map_sub,h d hd,h' d hd]

theorem Same.linear [Module ℝ E] [Module ℝ V] [DecidableEq ι] (h : Same n x y)
    (L : E →ₗ[ℝ] V) : Same n (linear L x) (linear L y) :=
  fun d hd => by rw [term_linear,term_linear,h d hd]

theorem flat_initial (h : Flat x) : term 0 x = 0 :=
  (h _ (by simp)).trans (map_zero _)

theorem flat_linear [Module ℝ E] [Module ℝ V] [DecidableEq ι] (h : Flat x)
    (L : E →ₗ[ℝ] V) : Flat (linear L x) := by
  simpa only [map_zero] using h.linear L

theorem stabilize (H : Series ι E → Series ι E) (h₀ : ∀ x, Flat x → Flat (H x))
    (hs : ∀ x y, Flat x → Flat y → ∀ n, Same n x y → Same (n+1) (H x) (H y)) :
    ∃ r : Series ι E, Flat r ∧ H r = r := by
  let a (m : ℕ) := H^[m] 0
  have ha (m) : a (m+1) = H (a m) := Function.iterate_succ_apply' H m 0
  have hf (m) : Flat (a m) := by
    induction m with
    | zero => exact same_refl 2 0
    | succ m ih => rw [ha]; exact h₀ _ ih
  have he (n m : ℕ) (hm : n ≤ m) : Same n (a n) (a m) := by
    induction n generalizing m with
    | zero => exact fun d hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => rw [ha,ha m]; exact hs _ _ (hf _) (hf _) n (ih m (by omega))
  let r := ofFn fun d : ι →₀ ℕ => term d (a (d.degree+1))
  have hr (n) : Same n r (a n) := fun d hd =>
    he (d.degree+1) n hd d (Nat.lt_succ_self _)
  have hz : Flat r := (hr 2).trans (hf 2)
  refine ⟨r,hz,Series.ext fun d => ?_⟩
  have h := hs r _ hz (hf d.degree) d.degree (hr d.degree)
  rw [← ha] at h
  exact h d (Nat.lt_succ_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
