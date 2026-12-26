module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Segment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Active
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The increments of the drift on a segment of the time: the contraction of a low table with
a noise matrix, and the product of two low tables with the current tables. The cost is the cost of
the rows of the segment, up to a small power of the cost of the whole time. See positive/insert.md,
the rough estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b b' n r₀ m : ℕ}
  [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]

/-- The rows with a time in the segment. -/
def within {D : Type} (time : O → ℕ) (J : Finset ℕ) (K : Matrix O D ℝ) : Matrix O D ℝ :=
  Matrix.of fun o x => if time o ∈ J then K o x else 0

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [DecidableEq O] in
theorem norm_within_le {D : Type} [Fintype D] [DecidableEq D] (time : O → ℕ) (J : Finset ℕ)
    (K : Matrix O D ℝ) : norm 4 (within time J K) ≤ norm 4 K := by
  classical
  have h : within time J K = rowPart (fun o => decide (time o ∈ J)) true K := by
    refine Matrix.ext fun o x => ?_
    simp only [within, of_apply, rowPart_apply, decide_eq_true_eq]
  rw [h]
  exact norm_rowPart_le _ _ K

/-- The increment of the contraction at a time. -/
def driftStep (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (H : Matrix (O × Old V n) C ℝ) (j : ℕ)
    (q : Split V b n) (c : C) : ℝ := ∑ o with time o = j, K o q.2.1 * H (o,⟨q.1,q.2.2⟩) c

/-- The increment of the product at a time. -/
def twinStep (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (j : ℕ) (q : Split V (b+b') n) (c : C) : ℝ :=
  ∑ o with time o = j, K o (fun a => q.2.1 (Fin.castAdd b' a)) *
    L o (fun a => q.2.1 (Fin.natAdd b a)) * G o ⟨q.1,q.2.2⟩ c

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [DecidableEq O] in
/-- A prefix sum over the rows of a segment has the increments of the full sum on the segment. -/
theorem prefix_step (time : O → ℕ) (J : Finset ℕ) (f : O → ℝ) :
    (0 ∈ J → ∑ o with time o = 0, f o = ∑ o with time o ≤ 0, if time o ∈ J then f o else 0) ∧
    ∀ j, j+1 ∈ J → ∑ o with time o = j+1, f o =
      ∑ o with time o ≤ j+1, (if time o ∈ J then f o else 0) -
        ∑ o with time o ≤ j, if time o ∈ J then f o else 0 := by
  constructor
  · intro h
    simp only [Nat.le_zero]
    exact sum_congr rfl fun o ho => by rw [ite_eq_left ((mem_filter.mp ho).2 ▸ h)]
  · intro j h
    simp only [sum_filter]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    by_cases h1 : time o ≤ j
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1, sub_self]
    · by_cases h2 : time o = j+1
      · rw [ite_eq_left h2, ite_eq_left h2.le, ite_eq_left (h2 ▸ h), ite_eq_right h1, sub_zero]
      · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h1, sub_zero]

/-- The increments of an insertion of prefix tables split. -/
theorem splits_of_insertion {T : ℕ} (Λ : Scale V) (P : ∀ k, Pick b k → Prop)
    [∀ k, DecidablePred (P k)] {M : Split V b n → ℕ × C → ℝ} {c : ℝ}
    (h : (prefixCosting C).le (insertion Λ P M) c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < T)
    {f : ℕ → Split V b n → C → ℝ} (h0 : 0 ∈ J → ∀ q i, f 0 q i = M q (0,i))
    (h1 : ∀ j, j+1 ∈ J → ∀ q i, f (j+1) q i = M q (j+1,i) - M q (j,i)) :
    Row.Splits T (fun j => Matrix.of fun z i => insertion Λ P (f j) z i) (· ∈ J) c := by
  refine splits_of_cost h hJ (fun hj => Matrix.ext fun z i => ?_) fun j hj => Matrix.ext fun z i => ?_
  · simp only [of_apply, insertion, h0 hj]
  · simp only [of_apply, insertion, h1 j hj, Matrix.sub_apply]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    split_ifs
    · rw [mul_sub]
    · rw [sub_self]

/-- The contraction of a low table with a noise matrix on a segment. The gain is on the low table
or on the noise matrix, for the whole time. -/
theorem drift_segment_on {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m T : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {H : Matrix (O × Old V n) C ℝ} {α η θ E : ℝ}, norm 4 K ≤ α →
          norm 4 H ≤ η → Level (fun o y c => H (o,y) c) → 0 ≤ θ → θ ≤ 1 → ((b:ℝ)+3)/2 ≤ θ * E →
          (NewGain Λ r₀ m 4 K α E ∨ FlowOn Λ r₀ m H η (2*E)) →
          ∀ J : Finset ℕ, (∀ j ∈ J, j < T) →
            Row.Splits T (fun j => Matrix.of fun z i => insertion Λ P (driftStep time K H j) z i)
              (· ∈ J) (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * ((norm 4 (within time J K) *
                norm 4 (within (fun p : O × Old V n => time p.1) J H))^(1-θ) * (α * η)^θ))) := by
  obtain ⟨D,hD,h⟩ := insertion_mix hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m T} hΛ hr P _ time {K H α η θ E} hK hH hs hθ hθ1 hE hg
    J hJ => ?_⟩
  have hα := (norm_nonneg 4 K).trans hK
  have hη := (norm_nonneg 4 H).trans hH
  set K' := within time J K
  set H' := within (fun p : O × Old V n => time p.1) J H
  have hK' : norm 4 K' ≤ α := (norm_within_le time J K).trans hK
  have hH' : norm 4 H' ≤ η := (norm_within_le _ J H).trans hH
  have hs' : Level (fun o y c => H' (o,y) c) := fun o k y c i => by
    simp only [H', within, of_apply]
    split_ifs
    · exact hs o k y c i
    · rfl
  have hev : Even (driftTable time K' H') := fun k x y c i => by
    simp only [driftTable]
    exact sum_congr rfl fun o _ => congrArg (_ * ·) (hs' o k y c i.2)
  have h1 : (prefixCosting C).le (driftTable time K' H') (norm 4 K' * norm 4 H') :=
    cost_drift_free time K' H'
  have h2 := h (Λ := Λ) (prefixCosting C) hΛ hr P hev (f := α * η)
    (mul_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _))
    (mul_le_mul hK' hH' (norm_nonneg 4 _) hα) hθ hθ1 hE h1 fun i hi a s δ => by
      have hd := decay_nonneg r₀ i E
      rcases hg with hg | hg
      · have h3 (t : Fin (Λ.T / width Λ (r₀*2^i) + 4)) :
            norm 4 (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K') ≤ α * decay r₀ i E := by
          have h4 : columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K' =
              within time J (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K) := by
            refine Matrix.ext fun o x => ?_
            simp only [columnPart_apply, K', within, of_apply]
            split_ifs <;> rfl
          rw [h4]
          exact (norm_within_le time J _).trans (hg.2 i hi a δ t)
        have h5 := contract_max K' H' (newLabel Λ (width Λ (r₀*2^i)) a δ)
          (oldLabel Λ (width Λ (r₀*2^i)) s) time (mul_nonneg hα hd) h3
        refine (prefixCosting C).mono ?_ (cost_drift Λ h5)
        calc _ ≤ α * decay r₀ i E * η := mul_le_mul_of_nonneg_left hH' (mul_nonneg hα hd)
          _ = _ := by ring
      · have h3 (t : Fin (Λ.T / width Λ (r₀*2^i) + 4)) (ht : Active Λ (width Λ (r₀*2^i)) t) :
            norm 4 (rowPart (fun p : O × Old V n => oldLabel Λ (width Λ (r₀*2^i)) s p.2) t H') ≤
              η * decay r₀ i (2*E) := by
          have h4 : rowPart (fun p : O × Old V n => oldLabel Λ (width Λ (r₀*2^i)) s p.2) t H' =
              within (fun p : O × Old V n => time p.1) J
                (rowPart (fun p : O × Old V n => oldLabel Λ (width Λ (r₀*2^i)) s p.2) t H) := by
            refine Matrix.ext fun o x => ?_
            simp only [rowPart_apply, H', within, of_apply]
            split_ifs <;> rfl
          rw [h4]
          exact (norm_within_le _ J _).trans (hg.2 i hi s t ht)
        have h5 := contract_active Λ _ a s δ time K' H' (mul_nonneg hη (decay_nonneg _ _ _)) h3
        refine (prefixCosting C).mono ?_ (cost_drift Λ h5)
        have h6 : √(norm 4 H' * (η * decay r₀ i (2*E))) ≤ η * decay r₀ i E := by
          refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hη hd, ?_⟩
          rw [mul_pow, decay_sq, sq η, mul_assoc]
          exact mul_le_mul_of_nonneg_right hH' (mul_nonneg hη (decay_nonneg _ _ _))
        calc _ ≤ α * (η * decay r₀ i E) := mul_le_mul hK' h6 (Real.sqrt_nonneg _) hα
          _ = _ := by ring
  have e1 (q : Split V b n) (i : C) (o : O) : K' o q.2.1 * H' (o,⟨q.1,q.2.2⟩) i =
      if time o ∈ J then K o q.2.1 * H (o,⟨q.1,q.2.2⟩) i else 0 := by
    simp only [K', H', within, of_apply]
    split_ifs <;> simp
  refine splits_of_insertion Λ P h2 hJ (fun h0 q i => ?_) fun j hj q i => ?_
  · simp only [driftStep, driftTable, e1]
    exact (prefix_step time J fun o => K o q.2.1 * H (o,⟨q.1,q.2.2⟩) i).1 h0
  · simp only [driftStep, driftTable, e1]
    exact (prefix_step time J fun o => K o q.2.1 * H (o,⟨q.1,q.2.2⟩) i).2 j hj

/-- The contraction of a low table with a noise matrix on a segment. The gain is on the low table
or on the noise matrix, for the whole time. -/
theorem drift_segment {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m T : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {H : Matrix (O × Old V n) C ℝ} {α η θ E : ℝ}, norm 4 K ≤ α →
          norm 4 H ≤ η → Level (fun o y c => H (o,y) c) → 0 ≤ θ → θ ≤ 1 → ((b:ℝ)+3)/2 ≤ θ * E →
          (NewGain Λ r₀ m 4 K α E ∨ FlowGain Λ r₀ m H η (2*E)) →
          ∀ J : Finset ℕ, (∀ j ∈ J, j < T) →
            Row.Splits T (fun j => Matrix.of fun z i => insertion Λ P (driftStep time K H j) z i)
              (· ∈ J) (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * ((norm 4 (within time J K) *
                norm 4 (within (fun p : O × Old V n => time p.1) J H))^(1-θ) * (α * η)^θ))) := by
  obtain ⟨D,hD,h⟩ := drift_segment_on hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m T} hΛ hr P _ time {K H α η θ E} hK hH hs hθ hθ1 hE hg =>
    h hΛ hr P time hK hH hs hθ hθ1 hE ?_⟩
  exact hg.imp_right fun h₁ => ⟨h₁.1,fun i hi s t _ => h₁.2 i hi s t⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
