module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Weak
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! Retaining a small power of the original mark while taking an additional restriction
of a column. This is used for the static third cumulants in positive/creation.md (6).
The fourth sums on windows use only the unmarked matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale NewGain SumGain decay)

variable {V O : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
  {K d : ℕ} [NeZero d] {X : Option (Set V) → Matrix O (Fin d → Slot V K) ℝ}
  {Λ : Scale V} {J ℓ : ℕ} {θ α β p e : ℝ}

omit [DecidableEq O] in
theorem MarkedColumns.part_le (h : MarkedColumns X) (hp : 1 < p) (I : Option (Set V))
    {D : Type} [DecidableEq D] (l : (Fin d → Slot V K) → D) (t : D) :
    norm p (columnPart l t (X I)) ≤ norm p (columnPart l t (X none)) := by
  classical
  rcases I with _ | I
  · exact le_rfl
  let f := fun x : Fin d → Slot V K => decide (sites x 0 ∈ I)
  have h₁ : columnPart l t (X (some I)) = columnPart f true (columnPart l t (X none)) := by
    ext o z
    simp only [columnPart_apply,h.mark,f,decide_eq_true_eq]
    split_ifs <;> rfl
  rw [h₁]
  exact Insert.norm_part_le hp _ _ _

omit [DecidableEq O] in
theorem MarkedColumns.norm_le (h : MarkedColumns X) (hp : 1 < p) (I : Option (Set V)) :
    norm p (X I) ≤ norm p (X none) := by
  have h₁ := h.part_le hp I (fun _ => ()) ()
  rwa [columnPart_eq_self (fun _ => rfl),columnPart_eq_self (fun _ => rfl)] at h₁

theorem mark_interpolate {x a b : ℝ} (h : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : x ≤ a^(1-θ) * b^θ := by
  have h₁ := mul_le_mul (Real.rpow_le_rpow h ha (sub_nonneg.mpr hθ1))
    (Real.rpow_le_rpow h hb hθ) (Real.rpow_nonneg h _) (Real.rpow_nonneg (h.trans ha) _)
  rwa [← Real.rpow_add_of_nonneg h (sub_nonneg.mpr hθ1) hθ,sub_add_cancel,Real.rpow_one] at h₁

omit [DecidableEq O] in
theorem MarkedColumns.interpolate (h : MarkedColumns X) (hp : 1 < p) (I : Option (Set V))
    (hX : NewGain (fine K Λ) (rankBase Λ) ℓ p (X none) α e) (hI : norm p (X I) ≤ β)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    NewGain (fine K Λ) (rankBase Λ) ℓ p (X I) (α^(1-θ) * β^θ) (e * (1-θ)) := by
  refine ⟨mark_interpolate (norm_nonneg _ _) ((h.norm_le hp I).trans hX.1) hI hθ hθ1,?_
    ⟩
  intro i hi a δ t
  have h₁ := (h.part_le hp I _ _).trans (hX.2 i hi a δ t)
  refine (mark_interpolate (norm_nonneg _ _) h₁ ((Insert.norm_part_le hp _ _ _).trans hI)
    hθ hθ1).trans_eq ?_
  rw [Real.mul_rpow ((norm_nonneg _ _).trans hX.1) (Insert.decay_nonneg _ _ _),
    decay,← Real.rpow_mul (Nat.cast_nonneg _),neg_mul,decay]
  ring

theorem MarkedColumns.sumGain (hX : MarkedColumns X) (hr : RankPlan Λ J ℓ)
    (hd : d ≤ 6) (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ)
    (h₀ : norm 4 (X none) ≤ α) (h : ∀ k, 2^k ≤ Λ.T+1 →
      Low.quad (fun c : Fin (2^k) => norm 4 (X (some (zone Λ k c)))) ≤ α * (((1:ℝ)/2)^k)^θ) :
    SumGain (fine K Λ) (rankBase Λ) ℓ (X none) (2 * 4^θ * α) e := by
  refine Insert.sumGain_of_cell ((hr.fine K).toRanks hd) hθ he hr.scale h₀ fun k hk a => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun c => norm 4
    (columnPart (Insert.cell (fine K Λ) k a) c (X none)) ^ 4) (2^k)]
  simp only [hX.norm_cell Λ (by norm_num : (1:ℝ) ≤ 4)]
  have h₁ := pow_le_pow_left₀ (Low.quad_nonneg _) (h k hk) 4
  rwa [Low.quad_pow] at h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
