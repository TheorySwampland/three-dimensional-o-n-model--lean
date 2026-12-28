module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Positivity

/-! First take the visit limit at a fixed depth, then let that depth
grow. The comparison with the moving depth is only required along
sequences of depths negligible compared with the available budget. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Asymptotics
open scoped Topology

theorem slow {B : ℕ → ℕ} (h : ∀ j, j^2 ≤ B j) :
    (fun j : ℕ => (j : ℝ)) =o[atTop] fun j => (B j : ℝ) := by
  have ht := (isLittleO_pow_pow_atTop_of_lt (show 1 < 2 from by decide)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, pow_one] at ht
  refine ht.trans_isBigO (IsBigO.of_norm_le fun j => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast h j

variable {σ V : Type*} [NormedAddCommGroup V] {l : Filter σ} [l.IsCountablyGenerated]
  {B : σ → ℕ} {x : σ → V} {y : ℕ → σ → V} {z : ℕ → V} {u : V}

theorem diagonal (hB : Tendsto B l atTop)
    (hy : ∀ j, Tendsto (y j) l (𝓝 (z j))) (hz : Tendsto z atTop (𝓝 u))
    (hm : ∀ τ : ℕ → σ, Tendsto τ atTop l →
      (fun j : ℕ => (j : ℝ)) =o[atTop] (fun j => (B (τ j) : ℝ)) →
      Tendsto (fun j => x (τ j) - y j (τ j)) atTop (𝓝 0)) :
    Tendsto x l (𝓝 u) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  have he (j : ℕ) : ∃ k : ℕ, j ≤ k ∧ j^2 ≤ B (s k) ∧
      ‖y j (s k) - z j‖ ≤ 1 / ((j:ℝ)+1) := by
    have ht := tendsto_sub_nhds_zero_iff.mpr ((hy j).comp hs)
    exact ((eventually_ge_atTop j).and (((hB.comp hs).eventually_ge_atTop (j^2)).and
      (ht.norm.eventually_le_const (by rw [norm_zero]; positivity)))).exists
  choose k hk h₁ h₂ using he
  have hu : Tendsto (fun j => y j (s (k j)) - z j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) h₂ tendsto_one_div_add_atTop_nhds_zero_nat)
  have hv := hm (s ∘ k) (hs.comp (tendsto_atTop_mono hk tendsto_id)) (slow h₁)
  exact ⟨k, by simpa only [Function.comp_apply, sub_add_sub_cancel, sub_add_cancel,
    zero_add] using (hv.add hu).add hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
