module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Flow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Variation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The insertions on a segment of the time. On a segment the cost without windows may be
much smaller than the gains on the windows allow; the two are combined by a geometric mean, and the
cost of a prefix family splits the increments of the segment. See positive/insert.md (8), (9), the
rough estimate and its combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

section Mix

variable {V ι : Type} [Fintype V] [DecidableEq V] {b n r₀ m : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem decay_anti (hr : 0 < r₀) (i : ℕ) {e e' : ℝ} (h : e ≤ e') : decay r₀ i e' ≤ decay r₀ i e :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.mul_pos hr (by positivity : 0 < 2^i))
    (neg_le_neg h)

/-- The restriction to pairs of windows does not raise a cost. -/
theorem blocks_le (Λ : Scale V) (𝒦 : Costing ι) (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3)
    {M : Split V b n → ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : 𝒦.le M c) : 𝒦.le (blocks Λ w a s δ M) c := by
  classical
  let g : Split V b n → ℝ := fun q => if hs : s.val < q.1.val then
    if Λ.height (q.2.2 ⟨s.val,hs⟩) / w + 1 = Λ.height (q.2.1 a) / w + δ.val then 1 else 0 else 0
  have hg : top (diagonal g) ≤ 1 := by
    refine top_le_of_quadratic zero_le_one fun x => ?_
    simp only [dotProduct, mulVec_diagonal, one_pow, one_mul]
    refine sum_le_sum fun q _ => ?_
    have h1 : g q = 0 ∨ g q = 1 := by simp only [g]; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rw [h1]
    · rw [zero_mul, mul_zero]; exact mul_self_nonneg _
    · rw [one_mul]
  have h1 := 𝒦.act_le hg hc h
  rw [one_mul] at h1
  refine (congrArg (𝒦.le · c) (funext fun q => funext fun i => ?_)).mp h1
  simp only [diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, blocks, block, g]
  split_ifs <;> simp

/-- An insertion with the small cost `x`, whose windows gain a large power of the rank from the
cost `f`. -/
theorem insertion_mix {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V ι : Type} [Fintype V] [DecidableEq V] {Λ : Scale V} (𝒦 : Costing ι) {n r₀ m : ℕ}, Λ.A = A →
      Ranks Λ b n r₀ m → ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)]
        {M : Split V b n → ι → ℝ}, Even M → ∀ {x f θ E : ℝ}, 0 ≤ x → x ≤ f → 0 ≤ θ → θ ≤ 1 →
        ((b:ℝ)+3)/2 ≤ θ * E → 𝒦.le M x →
          (∀ i < m, ∀ a s δ, 𝒦.le (blocks Λ (width Λ (r₀*2^i)) a s δ M) (f * decay r₀ i E)) →
          𝒦.le (insertion Λ P M) (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (x^(1-θ) * f^θ))) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V ι} _ _ {Λ} 𝒦 {n r₀ m} hΛ hr P _ {M} hM {x f θ E} hx hxf hθ hθ1 hE h0 h1 => ?_⟩
  have hf := hx.trans hxf
  have h₀ : 0 < r₀ := lt_of_lt_of_le Λ.one_le ((Nat.le_add_right _ _).trans hr.first)
  have hy : x ≤ x^(1-θ) * f^θ := by
    rcases hx.eq_or_lt with h2 | h2
    · rw [← h2]; positivity
    · calc x = x^(1-θ) * x^θ := by
            rw [← Real.rpow_add h2, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxf hθ) (by positivity)
  refine h Λ 𝒦 hΛ hr.height_pos hr.first hr.double hr.last P hM (by positivity) (𝒦.mono hy h0)
    fun i hi a s δ => ?_
  have hd := decay_nonneg r₀ i E
  have h2 := h1 i hi a s δ
  have h3 := blocks_le Λ 𝒦 (width Λ (r₀*2^i)) a s δ hx h0
  have h4 : min x (f * decay r₀ i E) ≤ x^(1-θ) * f^θ * decay r₀ i (((b:ℝ)+3)/2) := by
    have h5 : 0 ≤ min x (f * decay r₀ i E) := le_min hx (mul_nonneg hf hd)
    have h6 : min x (f * decay r₀ i E) ≤ x^(1-θ) * (f * decay r₀ i E)^θ := by
      rcases h5.eq_or_lt with h7 | h7
      · rw [← h7]; positivity
      · calc min x (f * decay r₀ i E) = (min x (f * decay r₀ i E))^(1-θ) *
              (min x (f * decay r₀ i E))^θ := by
              rw [← Real.rpow_add h7, sub_add_cancel, Real.rpow_one]
          _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h5 (min_le_left _ _) (by linarith))
              (Real.rpow_le_rpow h5 (min_le_right _ _) hθ) (by positivity) (by positivity)
    refine h6.trans ?_
    rw [Real.mul_rpow hf hd, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h8 : decay r₀ i E ^ θ = decay r₀ i (θ * E) := by
      rw [decay, decay, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    rw [h8]
    exact decay_anti h₀ i hE
  rcases min_cases x (f * decay r₀ i E) with h5 | h5
  · exact 𝒦.mono (h5.1.symm.le.trans h4) h3
  · exact 𝒦.mono (h5.1.symm.le.trans h4) h2

end Mix

section Split

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

/-- The increments of a prefix family with a finite cost split. -/
theorem splits_of_cost {K : ℕ} {Z : ℕ → Matrix R C ℝ} {c : ℝ} (h : Schatten.Cost Z c)
    {G : ℕ → Matrix R C ℝ} {P : ℕ → Prop} (hP : ∀ j, P j → j < K)
    (h0 : P 0 → G 0 = Z 0) (hG : ∀ j, P (j+1) → G (j+1) = Z (j+1) - Z j) : Row.Splits K G P c := by
  obtain ⟨T,_,t,X,V,h1,h2⟩ := h
  have hc : 0 ≤ c := (mul_nonneg (top_nonneg X) (norm_nonneg 4 V)).trans h2
  rcases Nat.eq_zero_or_pos K with hK | hK
  · exact ⟨0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0,
      fun a => a.elim0,fun j hj => absurd (hP j hj) (by omega),by simpa using hc⟩
  classical
  let V' : Matrix T C ℝ := rowPart (fun i => decide (t i < K)) true V
  have hV (i : T) (j : ℕ) (hj : j < K) (hi : t i = j) : V' i = V i := by
    funext c
    simp only [V', rowPart_apply, hi, hj, decide_true, ite_true]
  have hG' (j : ℕ) (hj : P j) (z : R) (c : C) : G j z c = ∑ i, if t i = j then X i z * V i c else 0 := by
    have h3 (s : ℕ) : Z s z c = ∑ i, if t i ≤ s then X i z * V i c else 0 := by
      rw [h1 s, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      simp only [transpose_apply, early, of_apply]
      split_ifs <;> simp
    cases j with
    | zero =>
      rw [h0 hj, h3]
      exact sum_congr rfl fun i _ => by simp only [Nat.le_zero]
    | succ j =>
      rw [hG j hj, Matrix.sub_apply, h3, h3, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h4 : t i ≤ j
      · rw [ite_eq_left (h4.trans (Nat.le_succ j)), ite_eq_left h4, ite_eq_right (by omega), sub_self]
      · by_cases h5 : t i = j+1
        · rw [ite_eq_left h5.le, ite_eq_right h4, ite_eq_left h5, sub_zero]
        · rw [ite_eq_right (by omega), ite_eq_right h4, ite_eq_right h5, sub_zero]
  refine ⟨1,fun _ => T,fun _ => inferInstance,fun _ i => if t i < K then t i else 0,fun _ => X,
    fun _ => V',fun _ i => by dsimp only; split_ifs <;> assumption,fun j hj => ?_,?_⟩
  · rw [univ_unique, sum_singleton]
    refine Matrix.ext fun z c => ?_
    rw [hG' j hj, Row.timed, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases h3 : t i < K
    · simp only [h3, ite_true]
      split_ifs with h4
      · rw [vecMulVec_apply, hV i j (hP j hj) h4]
      · rfl
    · have h4 : V' i = 0 := by
        funext c
        simp only [V', rowPart_apply, h3, decide_false, Bool.false_eq_true, ite_false, Pi.zero_apply]
      have h5 : t i ≠ j := fun h5 => h3 (h5 ▸ hP j hj)
      simp only [h3, h5, ite_false]
      split_ifs
      · rw [vecMulVec_apply, h4, Pi.zero_apply, mul_zero]
      · rfl
  · rw [univ_unique, sum_singleton]
    refine (min_le_left _ _).trans (le_trans ?_ h2)
    exact mul_le_mul_of_nonneg_left (norm_rowPart_le _ _ V) (top_nonneg X)

end Split

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
