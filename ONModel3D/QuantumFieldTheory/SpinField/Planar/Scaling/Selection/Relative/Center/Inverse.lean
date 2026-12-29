module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Substitution

/-! Invert the real step on arbitrary test series. First remove two
Picard iterates so the recursion runs in the flat subspace. Scalar
coordinates then give the inverse used by the moving posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries

variable {ι : Type} {E : Type*} [AddCommGroup E]

theorem contract (H : Series ι E → Series ι E)
    (h : ∀ x y n, Same n x y → Same (n+1) (H x) (H y)) :
    ∃! x : Series ι E, H x = x := by
  let a := H 0
  let b := H a
  let K := fun x => H (x+b) - b
  have hk (x) (hx : Flat x) : Flat (K x) := by
    have h₀ : Same 1 b a := h _ _ 0 (fun _ hd => (Nat.not_lt_zero _ hd).elim)
    have h₁ : Same 1 (x+b) a := by
      intro d hd
      rw [map_add,hx d (hd.trans (by decide)),map_zero,zero_add,h₀ d hd]
    have h₂ : Same 2 (H (x+b)) b := h _ _ 1 h₁
    exact fun d hd => by unfold K; rw [map_sub,h₂ d hd,sub_self,map_zero]
  obtain ⟨x,_,hx⟩ := stabilize K hk (fun x y _ _ n hxy =>
    (h _ _ n (hxy.add (same_refl n b))).sub (same_refl _ b))
  have he : H (x+b) = x+b := sub_eq_iff_eq_add.mp hx
  refine ⟨x+b,he,fun y hy => Series.ext fun d => ?_⟩
  have hs (n : ℕ) : Same n y (x+b) := by
    induction n with
    | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih => simpa only [hy,he] using h _ _ n ih
  exact hs _ d (Nat.lt_succ_self _)

variable [Fintype ι] {F : ι → MvPowerSeries ι ℝ}

theorem change_surjective [Module ℝ E] (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) :
    Function.Surjective (change (step F) (E := E)) := by
  intro y
  let H := fun x => y - (change (step F) x - x)
  obtain ⟨x,hx,_⟩ := contract H (fun _ _ n h => (same_refl (n+1) y).sub (change_test hz hd h))
  have he : y = x + (change (step F) x - x) := sub_eq_iff_eq_add.mp hx
  rw [add_comm,sub_add_cancel] at he
  exact ⟨x,he.symm⟩

theorem step_injective (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) :
    Function.Injective (subst (step F) : MvPowerSeries ι ℝ → MvPowerSeries ι ℝ) := by
  intro p q h
  rw [← sub_eq_zero,← subst_sub (hasSubst_of_constantCoeff_zero (step_zero hz))] at h
  have hv (n : ℕ) (d : ι →₀ ℕ) (he : d.degree = n) : coeff d (p-q) = 0 := by
    induction n using Nat.strong_induction_on generalizing d with
    | ind n ih =>
      rw [← Reverse.leading hz hd _ d (fun e he' => ih _ (lt_of_lt_of_eq he' he) e rfl),
        h,map_zero]
  apply MvPowerSeries.ext
  intro d
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hv _ d rfl))

theorem inverse (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) :
    ∃ b : ι → MvPowerSeries ι ℝ, (∀ i, constantCoeff (b i) = 0) ∧
      (∀ i, subst (step F) (b i) = X i) ∧ (∀ i, subst b (step F i) = X i) := by
  let Y (i : ι) := ofFn fun d => coeff d (X i : MvPowerSeries ι ℝ)
  choose x hx using fun i => change_surjective hz hd (Y i)
  let b (i : ι) := evaluate LinearMap.id (x i)
  have hb (i) : constantCoeff (b i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change term 0 (x i) = 0
    rw [← change_initial (step_zero hz) (x i),hx]
    exact constantCoeff_X i
  have hr (i) : subst (step F) (b i) = X i := by
    unfold b
    rw [← evaluate_change (step_zero hz),hx]
    rfl
  refine ⟨b,hb,hr,fun i => step_injective hz hd ?_⟩
  rw [undo (step_zero hz) hb hr,subst_X (hasSubst_of_constantCoeff_zero (step_zero hz))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
