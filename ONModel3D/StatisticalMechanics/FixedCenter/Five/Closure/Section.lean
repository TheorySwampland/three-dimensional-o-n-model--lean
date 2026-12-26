module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Input

/-! The height limit charges all five rotations to the same one-plane rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (action prismMap uniform rate side prismGain torusGain)
open Large.Plane (localRatio familyRatio)
open Large.Charge (pairFamily)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

open Moderate.Closure (exists_scale eventually_small log_familyRatio_le bulk_le_of_section free_of_step)
variable {t w C : ℝ} {l M : ℕ}

theorem scale_pos (l : ℕ) (ht : 0 < t) : 0 < scale l t := by
  have := p_gt; unfold scale; positivity

theorem torus (β : ℝ) (i j : Fin N) (n M : ℕ) [NeZero n] [NeZero M] (ht : 0 < t) :
    torusGain β (prismMap n M) i j (fun e => t * uniform e) =
      t^2 / 2 * prismGain β i j n M t * (n * M^2) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  unfold prismGain
  field_simp

theorem section_le [NeZero M] (hN : 10 ≤ N.val) (hβ : 0 < β) (hij : i ≠ j)
    (ht : 0 < t) (ht' : t ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (hl : ∀ᶠ a in atTop,
      let n := side a
      let P := prismMap n M
      20*p*4^l * torusGain β P i j (fun e => t * uniform e) ≤
        Real.log (familyRatio (pairFamily 5 (N := N) hN) Prod.fst (Large.target P)
          (fun _ => β) (action β P) fun _ e => w * uniform e) +
        16*slack * torusGain β P i j (fun e => w * uniform e) + C*t^power*(n * M^2)) :
    20*p*4^l * (t^2 / 2 * rate β i j M t) ≤
      (1 + 16*slack) * (w^2 / 2 * rate β i j M w) + C*t^power := by
  have hr := Large.Charge.hasRate hβ.le hij
  have h₁ := ((hr.side M ht ht').const_mul (t^2 / 2)).const_mul (20*p*4^l)
  have h₂ := ((hr.side M hw hw').const_mul (w^2 / 2)).const_mul (16*slack)

  rw [one_add_mul,add_right_comm,← sub_le_iff_le_add]
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (h₁.sub h₂) ?_
  filter_upwards [hl,log_familyRatio_le (r := 5) (N := N) hN (by omega)
    hβ.le hij M hw.ne' hε] with a ha he
  have hn : 0 < (side a:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  dsimp only at ha
  rw [torus β i j (side a) M ht,torus β i j (side a) M hw] at ha
  refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < side a * M^2)
  linarith only [ha,he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure
end
