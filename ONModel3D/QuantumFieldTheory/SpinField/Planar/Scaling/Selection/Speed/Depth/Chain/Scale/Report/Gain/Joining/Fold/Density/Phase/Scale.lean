module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The annulus is chosen by its physical radius. Recover its integer depth from a signed outer time and the number of periods already traversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Critical Filter Network Lag
open scoped Classical Topology

variable {κ : Type} (F : Flow.Frame κ) {j h n l : ℕ} {r : Spacing} {v : ℤ}

theorem same_scale (hh : h ≤ 2*j) :
    Axis.scale F (2*j-h) (2*j) = Axis.scale F 0 h := by
  apply Subtype.ext
  rw [Band.scale_div,Band.scale_div,pow_zero,div_one,div_eq_iff (pow_pos F.period_pos _).ne',
    ← pow_add,Nat.add_sub_of_le hh]

theorem live (K : ℕ) :
    ∀ᶠ j in atTop, ∀ h : ℕ, j/2 ≤ h → h ≤ 2*j → Band.Live F K (2*j) (2*j-h) := by
  have hp := tendsto_pow_const_div_const_pow_of_one_lt K F.period_gt
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hp.const_mul (6^K)).eventually_le_const
    (by simp : (6:ℝ)^K*0 < 1))
  filter_upwards [eventually_ge_atTop (2*M+2)] with j hj h h₁ h₂
  refine ⟨Nat.sub_le ..,?_⟩
  rw [same_scale F h₂,Band.scale_div,pow_zero,div_one]
  have ht := hM h (by omega)
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos F.period_pos _),one_mul] at ht
  rw [← mul_pow] at ht
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (show 2*j ≤ 6*h by omega) : ((2*j:ℕ):ℝ) ≤ 6*h) K).trans ht

theorem level (hr : r.val*F.ratio.val^n = F.period^v*F.period^j)
    (hn : l+1 ≤ n) (hh : (h:ℤ) = j+(v-((l+1)*F.long:ℕ))) :
    Relay.Layout.level F.ratio r (n-(l+1)) = Axis.scale F 0 h := by
  apply Subtype.ext
  rw [Band.scale_div,pow_zero,div_one]
  have hp : F.period^((l+1)*F.long) = F.ratio.val^(l+1) := by
    rw [mul_comm,pow_mul]
    rfl
  apply mul_right_cancel₀ (pow_pos F.period_pos ((l+1)*F.long)).ne'
  calc
    _ = r.val * F.ratio.val^n := by
      rw [hp]
      change F.ratio.val^(n-(l+1))*r.val*F.ratio.val^(l+1) = _
      rw [mul_comm _ r.val,mul_assoc,← pow_add,Nat.sub_add_cancel hn]
    _ = F.period^v * F.period^j := hr
    _ = _ := by
      have he : v+j = (h:ℤ)+((l+1)*F.long:ℕ) := by omega
      rw [← zpow_natCast,← zpow_add₀ F.period_pos.ne',he,zpow_add₀ F.period_pos.ne',
        zpow_natCast,zpow_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
