module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Kernel

/-! The marked kernel of a finite graph does not depend on the names of the sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Function FixedCenter.Large.Wick
open Mark (mass signSum pin)
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {J : W → W → ℝ}
  {ℓ : W → ℝ} (e : V ≃ W)

omit [Fintype V] [Fintype W] in
theorem update_reindex (r : W → ℝ) (i : V) (t : ℝ) :
    update (r ∘ e) i t ∘ e.symm = update r (e i) t := by
  funext x
  by_cases h : x = e i
  · subst h
    simp
  · rw [update_of_ne h, comp_apply, update_of_ne fun h' => h (by rw [← h', e.apply_symm_apply]),
      comp_apply, e.apply_symm_apply]

omit [Fintype V] [Fintype W] in
theorem sweep_reindex (f : (W → ℝ) → ℝ) (i : V) (r : W → ℝ) :
    sweep i (fun a => f (a ∘ e.symm)) (r ∘ e) = sweep (e i) f r := by
  simp only [sweep, update_reindex, comp_apply]

theorem walk_reindex (g : W → (W → ℝ) → ℝ) (n : ℕ) : ∀ (i : V) (r : W → ℝ),
    walk (fun x y => J (e x) (e y)) (fun x a => g (e x) (a ∘ e.symm)) n i (r ∘ e) =
      walk J g n (e i) r := by
  induction n with
  | zero => exact fun i r => sweep_reindex e (g (e i)) i r
  | succ n ih =>
    intro i r
    simp only [walk]
    refine Eq.trans ?_ (sweep_reindex e (fun a => ∑ x, J (e i) x * walk J g n x a) i r)
    refine congrArg (sweep i · (r ∘ e)) (funext fun a => ?_)
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [← ih, comp_assoc, e.symm_comp_self, comp_id]

theorem path_reindex (g : W → (W → ℝ) → ℝ) (i : V) (r : W → ℝ) :
    path (fun x y => J (e x) (e y)) (fun x a => g (e x) (a ∘ e.symm)) i (r ∘ e) =
      path J g (e i) r := tsum_congr fun n => walk_reindex e g n i r

theorem mass_reindex (r : W → ℝ) :
    mass (fun x y => J (e x) (e y)) (ℓ ∘ e) (r ∘ e) = mass J ℓ r := by
  rw [mass, mass, signSum, signSum, Fintype.card_congr e]
  refine congrArg (· / _) (Fintype.sum_equiv (e.arrowCongr (Equiv.refl ℤˣ)) _ _ fun s => ?_)
  have h (x : V) : signed s (r ∘ e) x = signed (e.arrowCongr (Equiv.refl ℤˣ) s) r (e x) := by
    simp [signed, Equiv.arrowCongr]
  congr 2
  congr 1
  · rw [energy, energy]
    refine congrArg (· / _) (Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_)
    rw [h, h]
  · exact Fintype.sum_equiv e _ _ fun x => by rw [h, comp_apply]

theorem kernel_reindex (r : W → ℝ) (i j : V) :
    Mark.kernel (fun x y => J (e x) (e y)) (ℓ ∘ e) (r ∘ e) i j = Mark.kernel J ℓ r (e i) (e j) := by
  rw [Mark.kernel_eq_path, Mark.kernel_eq_path, mass_reindex, ← path_reindex e]
  refine congrArg (path _ · i (r ∘ e) / _) (funext fun x => funext fun a => ?_)
  have h : mass (fun x y => J (e x) (e y)) (ℓ ∘ e) a = mass J ℓ (a ∘ e.symm) := by
    rw [← mass_reindex e, comp_assoc, e.symm_comp_self, comp_id]
  simp only [pin, h, e.injective.eq_iff]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
