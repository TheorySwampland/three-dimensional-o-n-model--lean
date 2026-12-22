module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Source

/-!
# Fixing the counts in both directions on a finite set of bonds

The selected bonds may share vertices with the residual graph. The identity
for the atom does not divide by its probability and still holds when the
residual source is impossible. This is the deletion formula in the first
section of `xy-threshold/arm.md` on physical currents.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open MeasureTheory StatisticalMechanics.PhaseDiagram.XY
open StatisticalMechanics.PhaseDiagram.XY.Current

variable {I E B D : Type} [Fintype I] [Fintype E] [Fintype B] [Fintype D]
  {A : E → ℝ} {p : Charge I}

/-- Fixed arrows supply their Poisson factors and their charge. -/
theorem sourceLaw_split_atom (e : B ⊕ D ≃ E) (q : E → Charge I)
    (ha : ∀ i, 0 ≤ A i) (hp : 0 < fourier q A p) (k : Arrow B → ℕ) :
    (sourceLaw q ha hp).toMeasure.real {m | (splitCounts e m).1 = k} =
      Current.weight (rate (A ∘ e ∘ Sum.inl)) k *
        coefficient (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
          (p * monomial (direction (q ∘ e ∘ Sum.inl)) k) / coefficient q A p := by
  let S := {m | (splitCounts e m).1 = k}
  let g := fun y => (splitCounts e).symm (k,y)
  have hi : Function.Injective g := fun _ _ he =>
    congrArg Prod.snd ((splitCounts e).symm.injective he)
  have hz (m) (hn : m ∉ Set.range g) :
      S.indicator (fun x => (sourceLaw q ha hp).toMeasure.real {x}) m = 0 := by
    apply Set.indicator_of_notMem
    intro hm
    change (splitCounts e m).1 = k at hm
    apply hn
    refine ⟨(splitCounts e m).2, ?_⟩
    simp only [g, ← hm, Prod.mk.eta, Equiv.symm_apply_apply]
  have ho := hasSum_coefficient (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
    (p * monomial (direction (q ∘ e ∘ Sum.inl)) k)
  have hs := (ho.mul_left (Current.weight (rate (A ∘ e ∘ Sum.inl)) k)).div_const (coefficient q A p)
  rw [real_eq_tsum _ S]
  apply HasSum.tsum_eq
  apply (hi.hasSum_iff hz).mp
  apply hs.congr_fun
  intro y
  have hy : g y ∈ S := by
    change (splitCounts e ((splitCounts e).symm (k,y))).1 = k
    rw [Equiv.apply_symm_apply]
  rw [Function.comp_apply, Set.indicator_of_mem hy, sourceLaw_sector]
  exact congrArg (· / coefficient q A p) (sector_split e q A p (k,y))

/-- Given the specified counts, the unseen arrows form one current with
the updated source. -/
theorem sourceLaw_split_fibre (e : B ⊕ D ≃ E) (q : E → Charge I)
    (ha : ∀ i, 0 ≤ A i) (hp : 0 < fourier q A p) (k : Arrow B → ℕ)
    (hr : 0 < fourier (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
      (p * monomial (direction (q ∘ e ∘ Sum.inl)) k)) (n : Arrow D → ℕ) :
    (sourceLaw q ha hp).toMeasure.real {(splitCounts e).symm (k,n)} =
      (sourceLaw q ha hp).toMeasure.real {m | (splitCounts e m).1 = k} *
        (sourceLaw _ (A := A ∘ e ∘ Sum.inr) (fun i => ha (e (.inr i))) hr).toMeasure.real {n} := by
  have hc : 0 < coefficient (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
      (p * monomial (direction (q ∘ e ∘ Sum.inl)) k) :=
    (div_pos_iff_of_pos_right (partition_pos _ _ _)).mp hr
  rw [sourceLaw_sector, sector_split, sourceLaw_split_atom, sourceLaw_sector,
    div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hc.ne']

omit [Fintype I] in
private theorem angle_delete (e : B ⊕ D ≃ E) (q : E → Charge I) (A : E → ℝ)
    (x : I → Circle) :
    angleWeight (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr) 1 x =
      Real.exp (-(∑ i : B, A (e (.inl i)) * re (q (e (.inl i)) x))) *
        angleWeight q A 1 x := by
  simp only [angleWeight, Pi.one_apply, mul_one, Function.comp_apply]
  rw [← Real.exp_add, ← e.sum_comp (fun i => A i * re (q i x)),
    Fintype.sum_sum_type, neg_add_cancel_left]

/-- The atom as one test of the original angular law. Only the energy of
the selected bonds is subtracted. -/
theorem sourceLaw_atom (j : B ↪ E) (q : E → Charge I) (ha : ∀ i, 0 ≤ A i)
    (hp : 0 < fourier q A p) (k : Arrow B → ℕ) :
    (sourceLaw q ha hp).toMeasure.real {m | m ∘ bothArrows j = k} =
      Current.weight (rate (A ∘ j)) k *
        angleAverage q A 1 (fun x => re ((p * monomial (direction (q ∘ j)) k) x) *
          Real.exp (-(∑ i, A (j i) * re (q (j i) x)))) / fourier q A p := by
  classical
  let e : B ⊕ ↥((Set.range j)ᶜ : Set E) ≃ E :=
    ((Equiv.ofInjective j j.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  refine (sourceLaw_split_atom e q ha hp k).trans ?_
  rw [angleAverage, fourier, ← mul_div_assoc, div_div_div_cancel_right₀ (partition_pos _ _ _).ne']
  unfold coefficient
  simp only [angle_delete e, mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
