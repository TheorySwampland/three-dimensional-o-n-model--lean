module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Reply

/-! The two orientations of the square function use the same marked live
drift. See positive/single.md, the proof for orders two and three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K m N : ℕ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {F : Flow V K} {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ}
  {l : ℝ} {s : V → ℕ}

/-- Regroup two free slots as a single column in square norm. -/
theorem flat_hs {M : Matrix (Fin K × V) V ℝ} {D : Matrix (Fin K) (V × V) ℝ}
    (he : ∀ k x y, M (k,x) y = D k (x,y)) : norm 2 M = norm 2 D := by
  apply (sq_eq_sq₀ (norm_nonneg 2 M) (norm_nonneg 2 D)).mp
  simp only [norm_two_sq, Fintype.sum_prod_type, he]

namespace Active

theorem perturb (hs : Active site step start s) (hδ : ∀ k x y, δ₂ k x y = δ₂ k y x)
    (τ : ℕ) (I : V → Prop) (P : V → V → Prop)
    (hP : (∀ z y, P z y ↔ I y) ∨ (∀ z y, P z y ↔ I z)) :
    norm 2 (keep (fun (p : Fin K × V) y => P p.2 y ∧ p.1.val < s y ∧
      p.1.val < s p.2 ∧ p.1.val < τ) (Matrix.of fun p y => δ₂ p.1 p.2 y)) ≤
      norm 2 (keep (fun (k : Fin K) (c : V × V) => I c.1 ∧ k.val < τ)
        (Matrix.of fun k c => maskTwo site m δ₂ k c.1 c.2)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg 2 _) ?_
  rw [norm_two_sq, norm_two_sq, Fintype.sum_prod_type]
  refine sum_le_sum fun k _ => ?_
  rw [Fintype.sum_prod_type]
  have key (x y : V) (Q : Prop) [Decidable Q] (h : Q → I x ∧ k.val < τ ∧ k.val < s x ∧ k.val < s y) :
      (if Q then δ₂ k x y else 0) ^ 2 ≤
        (if I x ∧ k.val < τ then maskTwo site m δ₂ k x y else 0) ^ 2 := by
    classical
    by_cases hq : Q
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := h hq
      simp [hq,h₁,h₂,maskTwo,hs.held k _ h₃,hs.held k _ h₄]
    · rw [ite_eq_right hq, zero_pow two_ne_zero]
      exact sq_nonneg _
  simp only [keep, of_apply]
  rcases hP with hP | hP
  · rw [sum_comm]
    refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    rw [hδ k z y]
    exact key y z (P z y ∧ k.val < s y ∧ k.val < s z ∧ k.val < τ)
      fun h => ⟨(hP z y).mp h.1,h.2.2.2,h.2.1,h.2.2.1⟩
  · exact sum_le_sum fun z _ => sum_le_sum fun y _ =>
      key z y (P z y ∧ k.val < s y ∧ k.val < s z ∧ k.val < τ)
        fun h => ⟨(hP z y).mp h.1,h.2.2.2,h.2.2.1,h.2.1⟩

theorem square (hs : Active site step start s) (h : Observed F step start γ δ₁ δ₂ l N)
    (hF : F.Symmetric) (hδ : ∀ k x y, δ₂ k x y = δ₂ k y x) (I : V → Prop) :
    norm 4 (keep (fun _ y => I y) (rowsTwo F s)) +
      norm 4 (keep (fun p _ => I p.2) (rowsTwo F s)) ≤
        2 * (√2 * √l * (gapThree F start I + startThree F I) +
          errTwo F m (maskTwo site m δ₂) l N I) := by
  have hl := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  let M (u : Fin m) : Matrix (V × V) V ℝ :=
    Matrix.of fun q y => F.frozenThree (fun x => start x u) q.1 (q.2,y)
  have h1 := rowsTwo_le h hs.order fun _ y => I y
  have h2 := rowsTwo_le h hs.order fun z _ => I z
  rw [phaseMean_root h.nonneg, ← mul_assoc, add_assoc] at h1 h2
  have h3 : root (fun u => norm 4 (keep (fun (_ : V × V) y => I y) (M u))) ≤
      gapThree F start I + startThree F I := by
    refine le_trans (le_of_eq ?_) (root_three_single_le F start I)
    congr 1
    funext u
    rw [← Schatten.norm_transpose (p := 4) (by norm_num)]
    congr 1
    refine Matrix.ext fun y q => ?_
    simp only [transpose_apply, keep, of_apply, M]
    rw [frozenThree_last hF, frozenThree_swap hF]
  have h4 : root (fun u => norm 4 (keep (fun (q : V × V) _ => I q.2) (M u))) ≤
      gapThree F start I + startThree F I := by
    refine le_trans (le_of_eq ?_) (root_three_le hF start I)
    congr 1
    funext u
    rw [← Schatten.norm_transpose (p := 4) (by norm_num) (keep (fun _ c => I c.1)
      (F.frozenThree fun x => start x u)), ← Insert.norm_rows (Equiv.prodComm V V)
      (keep (fun _ c => I c.1) (F.frozenThree fun x => start x u))ᵀ 4]
    congr 1
    refine Matrix.ext fun q y => ?_
    simp only [transpose_apply, keep, of_apply, M, submatrix_apply, id, Equiv.prodComm_apply,
      Prod.fst_swap]
    rw [frozenThree_swap hF, frozenThree_last hF, frozenThree_swap hF]
    rfl
  rw [two_mul, errTwo]
  refine add_le_add (h1.trans ?_) (h2.trans ?_)
  · exact add_le_add (mul_le_mul_of_nonneg_left h3 hl)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs.perturb hδ F.τ I (fun _ y => I y) (.inl fun _ _ => Iff.rfl)) zero_le_two))
  · exact add_le_add (mul_le_mul_of_nonneg_left h4 hl)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs.perturb hδ F.τ I (fun z _ => I z) (.inr fun _ _ => Iff.rfl)) zero_le_two))

end Active

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
