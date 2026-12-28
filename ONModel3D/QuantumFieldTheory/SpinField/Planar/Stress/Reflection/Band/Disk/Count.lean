module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Model
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Alignment

/-!
# Counting two compatible systems of sign constraints

After addition modulo two every nonempty fiber is a translate of
the zero fiber. Arbitrary changes on the exceptional vertices
translate the set of attained right-hand sides onto the whole cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def signs (A : (V → Bool) → Prop) : ℝ :=
  ∑ σ : V → Bool, if A σ then (1 : ℝ) else 0

private theorem signs_nonneg (A : (V → Bool) → Prop) : 0 ≤ signs A :=
  Finset.sum_nonneg fun _ _ => by split <;> simp

private def fiber (A : (V → Bool) → Prop) (B : (W → Bool) → Prop)
    (π : W → V) (τ : W → Bool) : ℝ :=
  signs (fun σ => A σ ∧ B (fun x => τ x ^^ σ (π x)))

private theorem fiber_sum (A : (V → Bool) → Prop) (B : (W → Bool) → Prop) (π : W → V) :
    (∑ τ, fiber A B π τ) = signs A * signs B := by
  unfold fiber signs
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : A σ
  · simp only [h, true_and, ite_true, one_mul]
    exact Equiv.sum_comp (Sign.flip (σ ∘ π)) (fun τ => if B τ then (1 : ℝ) else 0)
  · simp [h]

omit [Fintype V] [DecidableEq V] in
private theorem xor_iff (A : (V → Bool) → Prop)
    (ha : ∀ σ τ, A σ → A τ → A (fun x => σ x ^^ τ x))
    {σ τ : V → Bool} (h : A τ) : A (fun x => σ x ^^ τ x) ↔ A σ := by
  refine ⟨fun h' => ?_, fun h' => ha _ _ h' h⟩
  have e : (fun x => (σ x ^^ τ x) ^^ τ x) = σ := by
    funext x
    cases σ x <;> cases τ x <;> rfl
  exact e ▸ ha _ _ h' h

omit [Fintype W] [DecidableEq W] in
private theorem fiber_eq (A : (V → Bool) → Prop) (B : (W → Bool) → Prop) (π : W → V)
    (ha : ∀ σ τ, A σ → A τ → A (fun x => σ x ^^ τ x))
    (hb : ∀ σ τ, B σ → B τ → B (fun x => σ x ^^ τ x))
    {τ : W → Bool} (h : ∃ σ, A σ ∧ B (fun x => τ x ^^ σ (π x))) :
    fiber A B π τ = signs (fun σ => A σ ∧ B (σ ∘ π)) := by
  obtain ⟨σ, hσ, hτ⟩ := h
  unfold fiber signs
  refine (Equiv.sum_comp (Sign.flip σ) (fun u =>
    @ite ℝ (A u ∧ B (fun x => τ x ^^ u (π x))) (Classical.propDecidable _) 1 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : (fun x => τ x ^^ (Sign.flip σ u) (π x)) =
      (fun x => (u ∘ π) x ^^ (τ x ^^ σ (π x))) := by
    funext x
    change (τ x ^^ (u (π x) ^^ σ (π x))) = (u (π x) ^^ (τ x ^^ σ (π x)))
    rw [← Bool.xor_assoc, Bool.xor_comm (τ x), Bool.xor_assoc]
  have hu : A (Sign.flip σ u) ↔ A u := xor_iff A ha hσ
  by_cases h : A u ∧ B (u ∘ π) <;> simp only [e, hu, xor_iff B hb hτ, h, ite_false]

theorem sign_count (A : (V → Bool) → Prop) (B : (W → Bool) → Prop)
    (π : W → V) (d : Finset W)
    (ha : ∀ σ τ, A σ → A τ → A (fun x => σ x ^^ τ x))
    (hb : ∀ σ τ, B σ → B τ → B (fun x => σ x ^^ τ x))
    (hlift : ∀ τ : W → Bool, (∀ x ∈ d, τ x = false) →
      ∃ σ, A σ ∧ B (fun x => τ x ^^ σ (π x))) :
    let N := signs (fun σ => A σ ∧ B (σ ∘ π))
    signs A * signs B ≤ N * Fintype.card (W → Bool) ∧
      N * Fintype.card (W → Bool) ≤ 2 ^ d.card * (signs A * signs B) := by
  intro N
  have e : N * Fintype.card (W → Bool) = ∑ _ : W → Bool, N := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [e, ← fiber_sum A B π]
  constructor
  · refine Finset.sum_le_sum fun τ _ => ?_
    by_cases h : ∃ σ, A σ ∧ B (fun x => τ x ^^ σ (π x))
    · exact (fiber_eq A B π ha hb h).le
    have hz : fiber A B π τ = 0 :=
      Finset.sum_eq_zero fun σ _ => ite_eq_right (fun e => h ⟨σ,e⟩)
    rw [hz]
    exact signs_nonneg _
  · let ext (a : ↥d → Bool) (x : W) := if h : x ∈ d then a ⟨x,h⟩ else false
    calc
      _ ≤ ∑ τ, ∑ a : ↥d → Bool, fiber A B π (Sign.flip (ext a) τ) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        let a : ↥d → Bool := fun x => τ x
        have hz (x : W) (hx : x ∈ d) : Sign.flip (ext a) τ x = false := by
          change (τ x ^^ ext a x) = false
          simp [ext, hx, a]
        exact (fiber_eq A B π ha hb (hlift _ hz)).symm.le.trans
          (Finset.single_le_sum (f := fun b => fiber A B π (Sign.flip (ext b) τ))
            (fun _ _ => signs_nonneg _) (Finset.mem_univ a))
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
