module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Section
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # A common scalar bound on displaced probe matrix elements -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

open Ultra
open scoped InnerProductSpace

theorem allowance_limit {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    Tendsto (fun r => allowance (order κ r) (Energy.ticks r s))
      atTop (𝓝 (2*slope*(κ/s))) := by
  have hd : Tendsto (fun r => Real.exp (-(order κ r : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp (order_limit hκ)))
  simpa only [allowance,mul_zero,zero_add] using
    (hd.const_mul (8*(mass+1))).add ((ratio_limit hκ hs).const_mul (2*slope))

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, FiniteDimensional ℂ (E i)]
  (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
  (X Y : operators E) (u v : sections E) (odd : Bool)

include hp hn in
theorem row_bound :
    ∃ C : ℝ, ∀ i m L, 1400*m ≤ L →
      ‖⟪u.val i,displaced (A i) (X.val i) (Y.val i) odd m L (v.val i)⟫_ℂ -
        ⟪u.val i,centered (A i) (X.val i) (Y.val i) odd m L (v.val i)⟫_ℂ‖ ≤
        C * allowance m L := by
  obtain ⟨b,hb⟩ := X.property
  obtain ⟨c,hc⟩ := Y.property
  obtain ⟨f,hf⟩ := u.property
  obtain ⟨g,hg⟩ := v.property
  refine ⟨2 * |b| * |c| * |f| * |g|,fun i m L hL => ?_⟩
  have ha := allowance_nonneg m L
  have hX := (hb i).trans (le_abs_self _)
  have hY := (hc i).trans (le_abs_self _)
  have hu := (hf i).trans (le_abs_self _)
  have hv := (hg i).trans (le_abs_self _)
  rw [← inner_sub_right,← _root_.sub_apply]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (displaced_bound _ _ _ _ _ _ (hp i) (hn i) hL) (norm_nonneg _))) (norm_nonneg _)
    |>.trans ?_)
  calc
    _ ≤ |f| * (2 * allowance m L * |b| * |c| * |g|) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
