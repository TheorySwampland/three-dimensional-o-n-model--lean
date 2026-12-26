module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Input

/-! The section estimate with general multipliers on the two gains.
The limit in the first dimension merges the family of orthogonal planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure

open Filter
open Large (action prismMap uniform rate side torusGain)
open Large.Plane (familyRatio)
open Large.Charge (pairFamily)
open Five.Closure (torus)
open Moderate.Closure (log_familyRatio_le)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {t w A B R : ℝ} {m M : ℕ}

theorem section_le [NeZero M] (hN : 2*m ≤ N.val) (hN₃ : 3 ≤ N.val)
    (hβ : 0 < β) (hij : i ≠ j) (ht : 0 < t) (ht' : t ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (hl : ∀ᶠ a in atTop,
      let n := side a
      let P := prismMap n M
      A * torusGain β P i j (fun e => t * uniform e) ≤
        Real.log (familyRatio (pairFamily m (N := N) hN) Prod.fst (Large.target P)
          (fun _ => β) (action β P) fun _ e => w * uniform e) +
        B * torusGain β P i j (fun e => w * uniform e) + R*(n * M^2)) :
    A * (t^2 / 2 * rate β i j M t) ≤
      (1 + B) * (w^2 / 2 * rate β i j M w) + R := by
  have hr := Large.Charge.hasRate hβ.le hij
  have h₁ := ((hr.side M ht ht').const_mul (t^2 / 2)).const_mul A
  have h₂ := ((hr.side M hw hw').const_mul (w^2 / 2)).const_mul B
  rw [one_add_mul, add_right_comm, ← sub_le_iff_le_add]
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (h₁.sub h₂) ?_
  filter_upwards [hl, log_familyRatio_le (r := m) (N := N) hN hN₃ hβ.le hij M hw.ne' hε]
    with a ha he
  have hn : 0 < (side a:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  dsimp only at ha
  rw [torus β i j (side a) M ht, torus β i j (side a) M hw] at ha
  refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < side a * M^2)
  linarith only [ha, he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure
end
