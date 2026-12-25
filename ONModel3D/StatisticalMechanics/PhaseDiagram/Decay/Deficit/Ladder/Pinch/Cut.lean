module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Sum
import Mathlib.Algebra.Order.Star.Real

/-! Charges for the static rows, in the form of the fixed-division hypothesis in
`Cut.drift_term`. One column can carry a mark at the same time as the division of the rows.
See positive/pinch.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (within)
open Cut (part)

namespace Cut

variable {n α β : Type} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {K : ℕ}

/-- A division refining a partition of the observation rows. -/
theorem part_label (f : ℕ → β) (g : Fin K → α) (h : ∀ i j : Fin K, f i.val = f j.val → g i = g j)
    (X : Matrix (Fin K) n ℝ) :
    ∑ b, norm 4 (within Fin.val (part K f b) X) ^ 4 ≤ ∑ a, norm 4 (rowPart g a X) ^ 4 := by
  have h1 (b : β) : norm 4 (within Fin.val (part K f b) X) ^ 4 =
      ∑ a, norm 4 (within Fin.val (part K f b) (rowPart g a X)) ^ 4 := by
    rcases (part K f b).eq_empty_or_nonempty with h2 | ⟨j,hj⟩
    · have h3 (A : Matrix (Fin K) n ℝ) : within Fin.val (part K f b) A = 0 := by
        ext k a
        simp [within, h2]
      simp [h3, Schatten.norm_zero (show (1:ℝ) < 4 by norm_num)]
    let i : Fin K := ⟨j,(mem_part.mp hj).1⟩
    have h2 (a : α) : within Fin.val (part K f b) (rowPart g a X) =
        if g i = a then within Fin.val (part K f b) X else 0 := by
      ext k y
      by_cases hk : k.val ∈ part K f b
      · have he := h k i ((mem_part.mp hk).2.1.trans (mem_part.mp hj).2.1.symm)
        by_cases ha : g i = a <;> simp [within, rowPart_apply, hk, he, ha]
      · split_ifs <;> simp [within, hk]
    rw [sum_eq_single (g i)]
    · rw [h2, ite_eq_left rfl]
    · intro a _ ha
      rw [h2, ite_eq_right (Ne.symm ha), Schatten.norm_zero (by norm_num), zero_pow four_ne_zero]
    · simp
  simp only [h1]
  rw [sum_comm]
  exact sum_le_sum fun a _ => part_four Fin.val f (rowPart g a X)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem part_mark (f : ℕ → β) (I : n → Prop) (X : Matrix (Fin K) n ℝ) :
    ∑ b, norm 4 (within Fin.val (part K f b) (Low.keep (fun _ a => I a) X)) ^ 4 ≤
      ∑ b, norm 4 (within Fin.val (part K f b) X) ^ 4 := by
  classical
  refine sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg 4 _) ?_ 4
  have h1 : within Fin.val (part K f b) (Low.keep (fun _ a => I a) X) =
      columnPart (fun a => decide (I a)) true (within Fin.val (part K f b) X) := by
    ext k a
    simp only [within, Low.keep, columnPart_apply, of_apply, decide_eq_true_eq]
    split_ifs <;> rfl
  rw [h1]
  exact norm_columnPart_le _ _ _

end Cut

namespace Low

variable {V C n α β ι : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] {K m : ℕ}

/-- The fourth mean of the fourth sums over the observation cells. -/
def phaseCharge (T : Fin m → Matrix V C ℝ) (f : V → α) : ℝ :=
  fourthMean fun u => quad fun t => norm 4 (rowPart f t (T u))

omit [DecidableEq V] in
theorem phaseCharge_pow (T : Fin m → Matrix V C ℝ) (f : V → α) :
    phaseCharge T f ^ 4 = (∑ u, ∑ t, norm 4 (rowPart f t (T u)) ^ 4) / m := by
  simp only [phaseCharge, fourthMean_pow, quad_pow]

omit [DecidableEq V] in
/-- The two estimates for the same marked and divided static matrix. The measure of the
largest phase group is at most `d/m`. The estimate is preserved by arbitrary refinement. -/
theorem phaseRows_divided (step : V × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ)
    (f : V → α) (g : Fin m → β) {d : ℝ} (hd : ∀ b, (#{u | g u = b} : ℝ) ≤ d)
    (q : ℕ → ι) (hq : ∀ i j : Fin K, q i.val = q j.val →
      (f (step.symm i).1, g (step.symm i).2) = (f (step.symm j).1, g (step.symm j).2))
    (I : C → Prop) :
    ∑ b, norm 4 (within Fin.val (part K q b)
      (keep (fun _ a => I (p a)) (phaseRows step w τ e c p T))) ^ 4 ≤
        min ((√2 * √l * root (fun u => norm 4 (keep (fun _ y => I y) (T u))))^4)
          ((√2 * √l)^4 * (d / m * phaseCharge T f ^ 4)) := by
  refine le_min ((Cut.part_four _ _ _).trans (pow_le_pow_left₀ (norm_nonneg 4 _) ?_ 4)) ?_
  · rw [keep_phaseRows (P := fun _ y => I y)]
    exact phaseRows_four step hl hw τ e c p hc _
  · rw [phaseCharge_pow]
    exact (Cut.part_mark q (fun a => I (p a)) _).trans
      ((Cut.part_label q (fun k => (f (step.symm k).1, g (step.symm k).2)) hq _).trans
        (phaseRows_sum step hl hw τ e c p hc T f g hd))

/-- Combining separate bounds for the mark and the cuts. -/
theorem fourth_interpolate {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : s ≤ min (a^4) (b^4)) :
    s ≤ √(a*b)^4 := by
  rw [show 4 = 2*2 from rfl, pow_mul (√_), Real.sq_sqrt (mul_nonneg ha hb)]
  rcases le_total a b with h1 | h1
  · exact (le_min_iff.mp h).1.trans (by
      rw [show 4 = 2*2 from rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; gcongr) 2)
  · exact (le_min_iff.mp h).2.trans (by
      rw [show 4 = 2*2 from rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; gcongr) 2)

end Low

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
