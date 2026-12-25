module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Cross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! The noise of the pair tables, divided into the rows which rise, the low insertions and the rows
of a fixed future, positive/controller.md, the section on the derivative to the next order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset Matrix

namespace Schatten

variable {l n ι : Type} [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

open scoped Classical in
/-- The rows with a property. -/
def rows (P : l → Prop) (M : Matrix l n ℝ) : Matrix l n ℝ :=
  Matrix.of fun a b => if P a then M a b else 0

theorem norm_rows_le (P : l → Prop) (M : Matrix l n ℝ) : norm 4 (rows P M) ≤ norm 4 M := by
  classical
  have h : rows P M = rowPart (fun a => decide (P a)) true M := by
    ext a b
    simp [rows,rowPart]
  rw [h]
  exact norm_rowPart_le _ _ M

theorem norm_rows_mono {P P' : l → Prop} (h : ∀ a, P a → P' a) (M : Matrix l n ℝ) :
    norm 4 (rows P M) ≤ norm 4 (rows P' M) := by
  have h₁ : rows P M = rows P (rows P' M) := by
    ext a b
    simp only [rows,of_apply]
    by_cases h₂ : P a
    · simp [h₂,h a h₂]
    · simp [h₂]
  rw [h₁]
  exact norm_rows_le P _

/-- Rows which are covered by finitely many groups. -/
theorem norm_rows_cover {M : Matrix l n ℝ} {P : l → Prop} {Q : ι → l → Prop}
    (h : ∀ a, P a → (∃ i, Q i a) ∨ ∀ b, M a b = 0) :
    norm 4 (rows P M) ≤ ∑ i, norm 4 (rows (Q i) M) := by
  classical
  let f (a : l) : Option ι := if h : ∃ i, Q i a then some h.choose else none
  have hf (a : l) (i : ι) (hi : f a = some i) : Q i a := by
    simp only [f] at hi
    split_ifs at hi with h₁
    rw [← Option.some.inj hi]
    exact h₁.choose_spec
  have h₁ : rows P M = ∑ i, rows (fun a => P a ∧ f a = some i) M := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [rows,of_apply]
    by_cases ha : P a
    · rcases h a ha with h₂ | h₂
      · have h₃ : f a = some h₂.choose := by simp only [f,h₂,dite_true]
        rw [ite_eq_left ha,sum_eq_single_of_mem h₂.choose (mem_univ _)]
        · rw [ite_eq_left ⟨ha,h₃⟩]
        · intro i _ hi
          exact ite_eq_right fun k => hi (Option.some.inj (k.2.symm.trans h₃))
      · simp [h₂ b]
    · simp [ha]
  rw [h₁]
  refine (norm_sum_le (by norm_num) _ _).trans (sum_le_sum fun i _ => ?_)
  exact norm_rows_mono (fun a ha => hf a i ha.2) M

end Schatten

namespace Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ} {site : Fin K → V}

/-- The noise of the tables with two labels, as rows of all steps. -/
def noiseMatrix (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ)
    (I I' : Option (Set V)) (Φ : Fin K → Ladder.Walk.Entry V → Ladder.Walk.Entry V → ℝ) :
    Matrix (Fin K × Cell J K V) (Cell J K V) ℝ :=
  Matrix.of fun p b => Schatten.raise Report.final (labelWeight site m A L T H v I)
    (labelWeight site m A L T H v I') Report.table p.1 (Φ p.1) p.2 b

/-- The noise is bounded by the frozen matrix with the factor of the rows which rise, the low
insertions, and the rows of the groups of a fixed future. -/
theorem climb_norm {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hJ : J ≤ 2*m) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ^ 2 ≤ τ/m) (I I' : Option (Set V))
    {G : ℕ → Ladder.Walk.Entry V → Ladder.Walk.Entry V → ℝ}
    (hG : ∀ k r (π : Equiv.Perm (Fin r)) y b, G k ⟨r,y ∘ π⟩ b = G k ⟨r,y⟩ b)
    {Φ X : Fin K → Ladder.Walk.Entry V → Ladder.Walk.Entry V → ℝ}
    (hΦ : ∀ k a b, Φ k a b = γ k * G k ⟨a.1+1,Fin.cons (site k) a.2⟩ b + X k a b)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → Fin K × Cell J K V → Prop)
    (hQ : ∀ (k : Fin K) (a : Cell J K V), k.val < a.2.2.val → labelWeight site m A L T H v I a ≠ 0 →
      ¬ (a.1.val + 1 ≤ J ∧ Rising A L T site H k a.2.1) → ∃ i, Q i (k,a)) :
    Schatten.norm 4 (noiseMatrix (J := J) site m A L T H v I I' Φ) ≤
      √2 * √(16 * Real.exp 1 * τ * v^2) * Schatten.norm 4 (markedMatrix I I'
        (pairMatrix (J := J) site m A L T H v fun k r x r' y => G k ⟨r,x⟩ ⟨r',y⟩)) +
      Schatten.norm 4 (noiseMatrix (J := J) site m A L T H v I I' X) +
      ∑ i, Schatten.norm 4 (Schatten.rows (Q i) (noiseMatrix (J := J) site m A L T H v I I' Φ)) := by
  classical
  let P (p : Fin K × Cell J K V) : Prop := p.2.1.val + 1 ≤ J ∧ Rising A L T site H p.1 p.2.2.1
  let N := noiseMatrix (J := J) site m A L T H v I I' Φ
  let M : Matrix (Fin K × Cell J K V) (Cell J K V) ℝ :=
    riseMatrix (J := J) site m A L T H v (fun k => γ k ^ 2) I fun k r x (b : Cell J K V) =>
      if k < b.2.2.val ∧ Marked I' b.2.1 then coef site m A L T H v b * G k ⟨r,x⟩ (Report.table b) else 0
  have h₁ : N = M + Schatten.rows P (noiseMatrix (J := J) site m A L T H v I I' X) +
      Schatten.rows (fun p => ¬ P p) N := by
    ext ⟨k,a⟩ b
    simp only [N,M,Matrix.add_apply,Schatten.rows,of_apply,noiseMatrix,Schatten.raise,riseMatrix,riseRow,
      Real.sqrt_sq (hγ k).1]
    by_cases hP : P (k,a)
    · have hP' : a.1.val + 1 ≤ J ∧ Rising A L T site H k a.2.1 := hP
      by_cases h₂ : k.val < a.2.2.val <;> by_cases h₃ : k.val < b.2.2.val <;>
        by_cases h₄ : Marked I a.2.1 <;> by_cases h₅ : Marked I' b.2.1 <;>
          simp [hP,hP'.1,hP'.2,h₂,h₃,h₄,h₅,labelWeight,Report.final,Report.table,hΦ]
      ring
    · have hP' : ¬ (a.1.val + 1 ≤ J ∧ Rising A L T site H k a.2.1) := hP
      have hP'' : ¬ (k.val < a.2.2.val ∧ a.1.val + 1 ≤ J ∧ Marked I a.2.1 ∧
          Rising A L T site H k a.2.1) := fun h => hP' ⟨h.2.1,h.2.2.2⟩
      rw [ite_eq_right hP'',ite_eq_right hP,ite_eq_left hP]
      ring
  have h₂ := rise_pair_norm (J := J) (site := site) (m := m) (A := A) (T := T) hL H hv hm hJ hτ
    (s := fun k => γ k ^ 2) (fun k => ⟨sq_nonneg _,(hγ k).2⟩) I I'
    (G := fun k r x r' y => G k ⟨r,x⟩ ⟨r',y⟩) fun k r π y r' y' => hG k r π y ⟨r',y'⟩
  have h₃ : Schatten.norm 4 (Schatten.rows (fun p => ¬ P p) N) ≤
      ∑ i, Schatten.norm 4 (Schatten.rows (Q i) N) := by
    refine Schatten.norm_rows_cover fun ⟨k,a⟩ ha => ?_
    by_cases h₄ : k.val < a.2.2.val ∧ labelWeight site m A L T H v I a ≠ 0
    · exact .inl (hQ k a h₄.1 h₄.2 ha)
    · refine .inr fun b => ?_
      simp only [N,noiseMatrix,Schatten.raise,of_apply]
      split_ifs with h₅
      · have h₆ : labelWeight site m A L T H v I a = 0 := by
          by_contra h₆
          exact h₄ ⟨h₅.1,h₆⟩
        rw [h₆]
        ring
      · rfl
  change Schatten.norm 4 N ≤ _
  conv_lhs => rw [h₁]
  refine (Schatten.norm_add_le (by norm_num) _ _).trans (add_le_add ?_ h₃)
  exact (Schatten.norm_add_le (by norm_num) _ _).trans (add_le_add h₂ (Schatten.norm_rows_le P _))

end Endpoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
