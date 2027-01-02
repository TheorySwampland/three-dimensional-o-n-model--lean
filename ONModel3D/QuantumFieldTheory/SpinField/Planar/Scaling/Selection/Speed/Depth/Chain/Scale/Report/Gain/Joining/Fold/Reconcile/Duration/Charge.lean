module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Timer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All normalized bridge and Gram graphs fit a logarithmic size bound. A common slope is enough even though their time offsets come from different breadths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration

open Filter Finset Network Meet Real
open Network.Flow (Frame Fit)
open Meet.Weight (actual threshold start)
open Reconcile.Projection (ShortRange tick)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}
    {κ : Type} {F : Frame κ} {b l s j : ℕ}

theorem charge (hf : Fit F) :
    ∃ C : ℕ, ∀ i d : Fin F.ends.count, ∀ n,
      Flow.expense F.ratio.val (F.bridge i d n).2 ≤ (C:ℝ) + n*2 := by
  let ε := min (1:ℝ) (min (F.ends.unit.val/4) (F.ends.unit.val/F.ratio.val))
  have hu := F.ends.unit.property
  have hB := F.ratio.property
  have hε : 0 < ε := lt_min one_pos (lt_min (div_pos hu (by norm_num)) (div_pos hu hB))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε*4 ≤ F.ends.unit.val :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : ε*F.ratio.val ≤ F.ends.unit.val :=
    (le_div_iff₀ hB).mp ((min_le_right _ _).trans (min_le_right _ _))
  suffices ∀ᶠ C : ℕ in atTop, ∀ i d : Fin F.ends.count, ∀ n,
      Flow.expense F.ratio.val (F.bridge i d n).2 ≤ (C:ℝ) + n*2 from this.exists
  refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
  let L := 1 + (F.ends.outer i).size + (F.ends.inner d).size
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (Flow.expense F.ratio.val (F.bridge i d 0).2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Flow.overhead L ε)] with C hc hd n
  cases n with
  | zero => simpa using hc
  | succ n =>
    refine ((hf.span_bridge hε₁ hε₂ hε₃ i d n).expense_short F.ratio_ge hε hε₁ hB
      (F.size_bridge i d n) (F.count_bridge i d n)).trans ?_
    exact add_le_add hd (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by norm_num))

theorem logarithmic (hf : Fit F) (hw : PositiveScale g w) (b : ℕ) :
    ∃ A : ℕ, ∀ᶠ s in g, ∀ l < 2*depth w b s, ∀ i d : Fin F.ends.count, ∀ n,
      n = 0 ∨ n = l+1 → ∀ t : F.Tone,
      t.val.val = Flow.shrink F.ratio.val F.period F.period_pos (F.bridge i d n) →
      F.size t ≤ A * window w s := by
  obtain ⟨C,hC⟩ := charge hf
  refine ⟨C + 4*(b+1),?_⟩
  filter_upwards [hw.upper_depth b,hw.large] with s hs ht l hl i d n hn t he
  rw [Frame.size,he,Flow.shrink,Flow.expense_scale]
  refine (hC i d n).trans ?_
  have h : (n:ℝ) ≤ 2 * depth w b s := by
    exact_mod_cast (show n ≤ 2*depth w b s by omega)
  push_cast
  linarith only [h,hs,le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) C) ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration
end
