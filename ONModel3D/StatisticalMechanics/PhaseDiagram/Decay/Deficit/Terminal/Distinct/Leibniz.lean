module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Line

/-! The product estimate for simultaneous normal differences on disjoint groups of slots, slow/translate.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset

variable {I J : Type} [DecidableEq I]

/-- Fix one telescoping order, independent of the values of the factors. -/
theorem selectors (s : Finset I) : ∃ W : I → I → Bool, ∀ f g : I → ℝ,
    (∏ j ∈ s, f j) - (∏ j ∈ s, g j) =
      ∑ i ∈ s, ∏ j ∈ s, if j = i then f j - g j else if W i j then f j else g j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => false,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨W,h⟩ := ih
    let U (i j : I) := if i = a then true else if j = a then false else W i j
    refine ⟨U,fun f g => ?_⟩
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    have h₁ : (∏ j ∈ insert a s, if j = a then f j-g j else if U a j then f j else g j) =
        (f a-g a) * (∏ j ∈ s, f j) := by
      rw [prod_insert ha,ite_eq_left rfl]
      refine congrArg _ (prod_congr rfl fun j hj => ?_)
      simp [U,ne_of_mem_of_not_mem hj ha]
    rw [h₁,show f a * (∏ j ∈ s, f j) - g a * (∏ j ∈ s, g j) =
      (f a - g a) * (∏ j ∈ s, f j) + g a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) by ring,
      h,mul_sum]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have hia := ne_of_mem_of_not_mem hi ha
    rw [prod_insert ha,ite_eq_right hia.symm,show U i a = false by simp [U,hia],ite_eq_right (by decide)]
    refine congrArg _ (prod_congr rfl fun j hj => ?_)
    simp only [U,ite_eq_right hia,ite_eq_right (ne_of_mem_of_not_mem hj ha)]

variable [Fintype J] [DecidableEq J] {S : Finset Site} {b : ℕ} {t A : ℝ}

/-- The evaluations needed for the next product differences. -/
def Available (S : Finset Site) (b : ℕ) (t A : ℝ) (f : (J → Site) → ℝ) : Prop :=
  ∀ n l : ℕ, n+l ≤ b → rect (fun _ => S) (fun x => diff n f (advance l x)) ≤ A*t^n

variable {f : (J → Site) → ℝ}

theorem Available.initial (h : Available S 0 t A f) : rect (fun _ => S) f ≤ A := by
  simpa only [diff_zero,advance_zero,pow_zero,mul_one] using h 0 0 le_rfl

theorem Available.take (h : Available S (b+1) t A f) :
    Available S b t A f := fun n l hl => h n l (by omega)

theorem Available.move (h : Available S (b+1) t A f) :
    Available S b t A (fun x => f (advance 1 x)) := by
  intro n l hl
  simp only [diff_move,advance_add]
  exact h n (1+l) (by omega)

theorem Available.change (h : Available S (b+1) t A f) :
    Available S b t (A*t) (fun x => f (advance 1 x) - f x) := by
  intro n l hl
  simp only [← diff_first]
  refine (h (n+1) l (by omega)).trans_eq ?_
  rw [pow_succ',mul_assoc]

variable [Fintype I] {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- Form the tensor on disjoint groups of slots. -/
def tensor (e : (Σ i, B i) ≃ J) (G : ∀ i, (B i → Site) → ℝ) (x : J → Site) : ℝ :=
  ∏ i, G i (fun a => x (e ⟨i,a⟩))

/-- Discrete Leibniz bound. One factor is differentiated at each step, and
some of the other factors are commonly translated. -/
theorem leibniz (e : (Σ i, B i) ≃ J) (ht : 0 ≤ t) (G : ∀ i, (B i → Site) → ℝ)
    (C : I → ℝ) (hc : ∀ i, 0 ≤ C i) (h : ∀ i, Available S b t (C i) (G i)) :
    rect (fun _ => S) (diff b (tensor e G)) ≤ (Fintype.card I * t)^b * ∏ i, C i := by
  induction b generalizing G C with
  | zero =>
    rw [diff_zero,pow_zero,one_mul]
    refine (rect_tensor e (fun _ => S) G).trans_le ?_
    exact prod_le_prod₀ (fun i _ => rect_nonneg _ _) fun i _ => (h i).initial
  | succ b ih =>
    obtain ⟨W,hw⟩ := selectors (univ : Finset I)
    let H (i j : I) (x : B j → Site) :=
      if j = i then G j (advance 1 x)-G j x else if W i j then G j (advance 1 x) else G j x
    let D (i j : I) := if j = i then C j*t else C j
    have hd (i j) : 0 ≤ D i j := by
      unfold D
      split_ifs
      · exact mul_nonneg (hc j) ht
      · exact hc j
    have hh (i j) : Available S b t (D i j) (H i j) := by
      unfold D H
      by_cases hj : j = i
      · simp only [ite_eq_left hj]
        exact (h j).change
      · simp only [ite_eq_right hj]
        split_ifs
        · exact (h j).move
        · exact (h j).take
    have h₁ : (fun x => tensor e G (advance 1 x) - tensor e G x) =
        fun x => ∑ i, tensor e (H i) x := by
      funext x
      exact hw (fun i => G i fun a => advance 1 x (e ⟨i,a⟩))
        (fun i => G i fun a => x (e ⟨i,a⟩))
    have h₂ (i) : (∏ j, D i j) = (∏ j, C j) * t := by
      have he (j) : D i j = C j * (if j = i then t else 1) := by
        simp only [D,mul_ite,mul_one]
      simp only [he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
    rw [diff_first,h₁,diff_sum]
    refine (rect_triangle univ _ _).trans ((sum_le_sum
      (fun i _ => ih (H i) (D i) (hd i) (hh i))).trans_eq ?_)
    simp only [h₂,sum_const,card_univ,nsmul_eq_mul,pow_succ]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
