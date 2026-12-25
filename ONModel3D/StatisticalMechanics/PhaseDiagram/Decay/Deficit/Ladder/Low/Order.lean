module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Noise
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The low orders: the changes of the frozen second and third cumulants, with one slot
restricted, are small in every moment, in terms of the start, the replies of the third order and
the replies to the drift. positive/single.md, the section on the second and the third order,
slow/triangle.md (3), (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}

/-- The two square functions of the second cumulants at the ends of any phase. -/
theorem rowsTwo_phase {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
    {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ}
    (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric) (hδ : ∀ k x y, δ₂ k x y = δ₂ k y x)
    (I : V → Prop) (t : Fin m) :
    norm 4 (keep (fun _ y => I y) (rowsTwo F fun x => start x t)) +
      norm 4 (keep (fun p _ => I p.2) (rowsTwo F fun x => start x t)) ≤
        2 * (√2 * √l * (gapThree F start I + startThree F I) + errTwo F m δ₂ l N I) := by
  have hl := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  let M (u : Fin m) : Matrix (V × V) V ℝ :=
    Matrix.of fun q y => F.frozenThree (fun x => start x u) q.1 (q.2,y)
  have hd (P : V → V → Prop) (hP : (∀ z y, P z y ↔ I y) ∨ ∀ z y, P z y ↔ I z) :
      norm 2 (keep (fun (p : Fin K × V) y => P p.2 y ∧ p.1.val < start y t ∧
        p.1.val < start p.2 t ∧ p.1.val < F.τ) (Matrix.of fun p y => δ₂ p.1 p.2 y)) ≤
      norm 2 (keep (fun (k : Fin K) (c : V × V) => I c.1 ∧ k.val < F.τ)
        (Matrix.of fun k c => δ₂ k c.1 c.2)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg 2 _) ?_
    rw [norm_two_sq, norm_two_sq, Fintype.sum_prod_type]
    refine sum_le_sum fun k _ => ?_
    rw [Fintype.sum_prod_type]
    have h1 (a b : V) (A B : Prop) (h2 : A → B) (hab : δ₂ k a b = δ₂ k a b) :
        keep (fun _ _ => A) (Matrix.of fun (_ _ : Unit) => δ₂ k a b) () () ^ 2 ≤
          keep (fun _ _ => B) (Matrix.of fun (_ _ : Unit) => δ₂ k a b) () () ^ 2 := by
      simp only [keep, of_apply]
      by_cases h3 : A
      · simp [h3, h2 h3]
      · rw [ite_eq_right h3, zero_pow two_ne_zero]; exact sq_nonneg _
    rcases hP with hP | hP
    · rw [sum_comm]
      refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
      have h3 := h1 y z (P z y ∧ k.val < start y t ∧ k.val < start z t ∧ k.val < F.τ)
        (I y ∧ k.val < F.τ) (fun h4 => ⟨(hP z y).mp h4.1, h4.2.2.2⟩) rfl
      simp only [keep, of_apply] at h3 ⊢
      rwa [hδ k z y]
    · refine sum_le_sum fun z _ => sum_le_sum fun y _ => ?_
      exact h1 z y (P z y ∧ k.val < start y t ∧ k.val < start z t ∧ k.val < F.τ)
        (I z ∧ k.val < F.τ) (fun h4 => ⟨(hP z y).mp h4.1, h4.2.2.2⟩) rfl
  have h0 (P : V → V → Prop) := rowsTwo_le (s := fun x => start x t) h
    (fun x u y h1 => h.sweep.order x u y t h1) P
  have h1 := h0 fun _ y => I y
  have h2 := h0 fun z _ => I z
  rw [phaseMean_root h.nonneg, ← mul_assoc] at h1 h2
  have h3 : root (fun u => norm 4 (keep (fun (_ : V × V) y => I y) (M u))) ≤
      gapThree F start I + startThree F I := by
    refine le_trans (le_of_eq ?_) (root_three_single_le F start I)
    congr 1
    funext u
    rw [← Schatten.norm_transpose (p := 4) (by norm_num)]
    congr 1
    refine Matrix.ext fun y q => ?_
    have h5 : F.frozenThree (fun x => start x u) q.1 (q.2,y) =
        F.frozenThree (fun x => start x u) y q := by
      rw [frozenThree_last hF, frozenThree_swap hF]
    simp only [transpose_apply, keep, of_apply, M]
    rw [h5]
  have h4 : root (fun u => norm 4 (keep (fun (q : V × V) _ => I q.2) (M u))) ≤
      gapThree F start I + startThree F I := by
    refine le_trans (le_of_eq ?_) (root_three_le hF start I)
    congr 1
    funext u
    rw [← Schatten.norm_transpose (p := 4) (by norm_num) (keep (fun _ c => I c.1)
      (F.frozenThree fun x => start x u)), ← Insert.norm_rows (Equiv.prodComm V V) (keep (fun _ c => I c.1) (F.frozenThree
        fun x => start x u))ᵀ 4]
    congr 1
    refine Matrix.ext fun q y => ?_
    simp only [transpose_apply, keep, of_apply, M, submatrix_apply, id, Equiv.prodComm_apply,
      Prod.fst_swap]
    have h5 : F.frozenThree (fun x => start x u) q.1 (q.2,y) =
        F.frozenThree (fun x => start x u) y (q.2,q.1) := by
      rw [frozenThree_swap hF, frozenThree_last hF, frozenThree_swap hF]
    rw [h5]; rfl
  have h5 := mul_le_mul_of_nonneg_left h3 hl
  have h6 := mul_le_mul_of_nonneg_left h4 hl
  have h7 := hd (fun _ y => I y) (Or.inl fun _ _ => Iff.rfl)
  have h8 := hd (fun z _ => I z) (Or.inr fun _ _ => Iff.rfl)
  rw [errTwo]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
