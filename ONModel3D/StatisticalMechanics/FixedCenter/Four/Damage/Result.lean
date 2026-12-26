module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Charge

/-! The deterministic loss in centerstep/stream.md (7). The bound is
supported only on the sides affected by a replacement. Its two parts
are evaluated on the old observation and the independent fresh sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem comparison_interval (G : Graph N V E) (t : E → ℝ) (I : Finset E)
    (hs : 0 < s) (j : ℕ) (x y : World N V E m) (hy : Positive G y)
    (hg : Label.Good C R (Fill.replaceWorld G I x y))
    (hT : ∀ i : Side E, radius G s i (now (Fill.replaceWorld G I x y) j) ∈ Set.Icc (1/2:ℝ) 2) :
    G.gain t s (now x j) - G.gain t s (now (Fill.replaceWorld G I x y) j) ≤
      bill G t I C s j x y := by
  have he := bonds_penalty G I hs j x y hy (fun i => (hT i).1)
  refine (compare_gain G t hs _ _ (penalty G I s j x y) he).trans ?_
  refine sum_le_sum fun i _ => ?_
  by_cases hi : hit G I i
  · rw [ite_eq_left hi, penalty, ite_eq_left hi]
    exact charge_le G t hs _ _ i y (hg.1 _) (hT i).2
  rw [ite_eq_right hi, penalty, ite_eq_right hi, charge, bonds_same G x y j s hi,
    bonds_same G x y j s hi]
  simp

theorem comparison (G : Graph N V E) (t : E → ℝ) (I : Finset E)
    (hs : 0 < s) (j : ℕ) (x y : World N V E m) (hy : Positive G y)
    (hg : Label.Good C R (Fill.replaceWorld G I x y))
    (hT : ∀ i : Side E, |G.T (Fill.replaceWorld G I x y).1 s
      (Mesh.X (Fill.replaceWorld G I x y).2 j) true i - 1| ≤ 1/2) :
    G.gain t s (now x j) - G.gain t s (now (Fill.replaceWorld G I x y) j) ≤
      bill G t I C s j x y := by
  refine comparison_interval G t I hs j x y hy hg fun i => ?_
  obtain ⟨hl,hu⟩ := abs_le.mp (hT i)
  unfold radius now
  dsimp only
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem fresh_nonneg (G : Graph N V E) (i : Side E) (y : World N V E m) : 0 ≤ fresh G i y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem old_nonneg (G : Graph N V E) (t : E → ℝ) (i : Side E) (s : ℝ) (x : Snapshot N V E) :
    0 ≤ old G t i s x := by
  unfold old
  positivity

theorem bill_nonneg (G : Graph N V E) (t : E → ℝ) (I : Finset E) (C s : ℝ) (j : ℕ)
    (x y : World N V E m) : 0 ≤ bill G t I C s j x y :=
  sum_nonneg fun _ _ => ite_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64)
    (sq_nonneg _)) (add_nonneg (old_nonneg _ _ _ _ _) (fresh_nonneg _ _ _))) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
