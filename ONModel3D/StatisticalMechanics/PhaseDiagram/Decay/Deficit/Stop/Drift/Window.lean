module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Peak
import Mathlib.Algebra.Order.Star.Real

/-! Gains on pairs of new and old windows. The cases are the static table, a square
summable table with no mark, and a square summable marked table with an unmarked old
factor. See positive/insert.md, the two low tables and (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Level NewGain RowOn width decay peak pairSum)

variable {V O C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype O] {b b' n r₀ m i : ℕ} {Λ : Scale V} {α β η E : ℝ} {X : Matrix O (Fin b → V) ℝ}
  {Y : Matrix O (Fin b' → V) ℝ} {W : O → Matrix (Old V n) C ℝ}

/-- Allowed window bounds for a low factor of a double insertion. -/
def Paired (Λ : Scale V) (r₀ m : ℕ) (X : Matrix O (Fin b → V) ℝ)
    (W : O → Matrix (Old V n) C ℝ) (α η E : ℝ) : Prop :=
  NewGain Λ r₀ m 4 X α (E + 3*Λ.A/16) ∨
    NewGain Λ r₀ m 2 X α (4*E) ∨
    (norm 2 X ≤ α ∧ ∀ o, RowOn Λ r₀ m (W o) η E)

theorem Paired.norm_le (h : Paired Λ r₀ m X W α η E) : norm 4 X ≤ α := by
  rcases h with h | h | h
  · exact h.1
  · exact (norm_four_le_two _).trans h.1
  · exact (norm_four_le_two _).trans h.1

theorem Paired.price_le (h : Paired Λ r₀ m X W α η E) (hW : Cover W η)
    (hT : 0 < Λ.T) (hr : 0 < r₀) (hi : i < m) (s : Fin 2) (a : Fin b) (δ : Fin 3) :
    pairSum Λ (width Λ (r₀*2^i)) X a δ (peak Λ W r₀ i s) ≤ α * (2*η) * decay r₀ i E := by
  have hα := (norm_nonneg _ _).trans h.norm_le
  have hη := hW.nonneg
  have hd := Insert.decay_nonneg r₀ i E
  obtain ⟨F,M,N,hF,rfl,h₁⟩ := hW
  have hm := Insert.pairSum_mono (Λ := Λ) (w := width Λ (r₀*2^i)) (X := X) a δ
    (Insert.peak_nonneg (r₀ := r₀) (i := i) s) fun t _ => Insert.peak_oldBound hF s t
  rcases h with h | h | h
  · refine hm.trans ((Insert.pair_count hT hr h le_rfl (norm_nonneg _ _) hi s a δ).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hα) hd
    rw [mul_assoc (4:ℝ),Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left h₁ zero_le_two
  · refine hm.trans ((Insert.pair_mix h le_rfl (norm_nonneg _ _) hi s a δ).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h₁.trans (show η ≤ 2*η by linarith)) hα) hd
  · exact (Insert.pair_peak_max h.1 hη h.2 hi s a δ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show η ≤ 2*η by linarith) hα) hd)

theorem paired_window (hT : 0 < Λ.T) (hr : 0 < r₀) (hW : Cover W η) (hs : Level fun o => W o)
    (hX : Paired Λ r₀ m X W α η E) (hY : Paired Λ r₀ m Y W β η E) :
    Cut.Window Λ r₀ m X Y W α β (2*η) E := by
  have hη := hW.nonneg
  refine ⟨by positivity,fun o => (hW.norm_le o).trans (by linarith),hs,
    fun i => peak Λ W r₀ i,fun _ _ => Insert.row_le_peak,
      fun _ hi => hX.price_le hW hT hr hi,fun _ hi => hY.price_le hW hT hr hi⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
