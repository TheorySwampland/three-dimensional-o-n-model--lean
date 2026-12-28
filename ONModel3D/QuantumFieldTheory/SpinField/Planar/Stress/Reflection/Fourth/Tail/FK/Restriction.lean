module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Edge

/-! # Restriction and marginalization of a finite product table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

variable {A E W : Type} [Fintype A] [Fintype E] [Fintype W] [DecidableEq E]

theorem restriction (p : E → W → ℝ) (hp : ∀ e, ∑ v, p e v = 1)
    (f : A → E) (hf : Function.Injective f) (a : A → W) :
    (∑ b : E → W, if b ∘ f = a then ∏ e, p e (b e) else 0) = ∏ i, p (f i) (a i) := by
  let g (e : E) (v : W) := if (∀ i, f i = e → v = a i) then p e v else 0
  have h (b : E → W) :
      (if b ∘ f = a then ∏ e, p e (b e) else 0) = ∏ e, g e (b e) := by
    by_cases hb : b ∘ f = a
    · rw [ite_eq_left hb]
      exact Finset.prod_congr rfl fun e _ =>
        (ite_eq_left (show ∀ i, f i = e → b e = a i by
          rintro i rfl
          exact congrFun hb i)).symm
    · rw [ite_eq_right hb]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      exact (Finset.prod_eq_zero (Finset.mem_univ (f i)) (ite_eq_right fun he => hi (he i rfl))).symm
  simp only [h]
  have he : (∑ b : E → W, ∏ e, g e (b e)) = ∏ e, ∑ v, g e v := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [he]
  symm
  refine Fintype.prod_of_injective f hf _ _ ?_ ?_
  · intro e h
    have hu (i) : f i ≠ e := fun hi => h ⟨i, hi⟩
    simpa only [g, hu, false_implies, implies_true, ite_true] using hp e
  · intro i
    have hh (v : W) : g (f i) v = if v = a i then p (f i) v else 0 := by
      have h' : (∀ j, f j = f i → v = a j) ↔ v = a i :=
        ⟨fun e => e _ rfl, fun e _ h' => (hf h').symm ▸ e⟩
      simp only [g, h']
    simp [hh]

theorem fiber_sum [DecidableEq A] (p : E → W → ℝ) (hp : ∀ e, ∑ v, p e v = 1)
    (f : A → E) (hf : Function.Injective f) (P : (A → W) → Prop) :
    (∑ b : E → W, if P (b ∘ f) then ∏ e, p e (b e) else 0) =
      ∑ a : A → W, if P a then ∏ i, p (f i) (a i) else 0 := by
  simp_rw [← restriction p hp f hf]
  have elem (a : A → W) : (if P a then ∑ b : E → W,
      if b ∘ f = a then ∏ e, p e (b e) else 0 else 0) =
      ∑ b : E → W, if b ∘ f = a then (if P (b ∘ f) then ∏ e, p e (b e) else 0) else 0 := by
    by_cases h : P a
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases he : b ∘ f = a <;> simp [he, h]
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases he : b ∘ f = a <;> simp [he, h]
  simp only [elem]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp

theorem coordinate (p : E → W → ℝ) (hp : ∀ e, ∑ v, p e v = 1)
    (i : E) (P : W → Prop) :
    (∑ b : E → W, if P (b i) then ∏ e, p e (b e) else 0) =
      ∑ a : W, if P a then p i a else 0 := by
  rw [show (∑ b : E → W, if P (b i) then ∏ e, p e (b e) else 0) =
    (∑ a : Unit → W, if P (a ()) then ∏ _ : Unit, p i (a ()) else 0) from
    (fiber_sum p hp (fun _ : Unit => i) (Function.injective_of_subsingleton _)
      (fun a => P (a ()))).trans (by simp)]
  exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun a => by simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
