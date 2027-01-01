module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choose the graph loss and the repriced local width before
the measured family. The latter fits the analytic margin of the
original kit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

open Letter.Period.Magnetic.Placement (loss)
open Network.Volume (unitVolume)

theorem choose_loss (F F' : Frame κ) (K : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ e > (0:ℝ), e * Arm.width F (K/4) ≤ 1 ∧
      32^3*e ≤ 1 ∧ loss F' (32^3*e) ≤ σ := by
  let l := 𝓝[>] (0:ℝ)
  have ht : Tendsto id l (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := ht.mul_const (Arm.width F (K/4))
  have h₂ := ht.const_mul (32^3 : ℝ)
  have h₃ := h₂.mul_const (gapRate F'.ratio.val * (8*unitVolume))
  rw [zero_mul] at h₁
  rw [mul_zero] at h₂
  rw [mul_zero,zero_mul] at h₃
  have he : ∀ᶠ e in l, 0 < e := self_mem_nhdsWithin
  exact (he.and ((h₁.eventually_le_const zero_lt_one).and
    ((h₂.eventually_le_const zero_lt_one).and (h₃.eventually_le_const hσ)))).exists

theorem price (M : Model F) (F' : Frame κ) (hF : F.ratio.val = F'.ratio.val)
    {σ : ℝ} (hw : 32^3*M.loss ≤ 1) (hσ : loss F' (32^3*M.loss) ≤ σ) :
    ∃ θ : Wide, loss F' θ.val ≤ σ ∧ Price M F' M.cost θ.val :=
  ⟨⟨32^3*M.loss,mul_nonneg (by norm_num) M.loss_pos.le,hw⟩,hσ,hF,le_rfl,le_rfl⟩

theorem narrow (M : Model F) (F' : Frame κ) (hF : F.period = F'.period)
    (hp : 0 < F'.protect) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8) :
    ∃ a : Spacing, Narrow M F' s a := by
  have h₀ := inv_pos.mpr F'.period_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le (inv_lt_one_of_one_lt₀ F'.period_gt)
  have hg := (ht.const_mul M.guard).const_mul 5
  rw [mul_zero,mul_zero] at hg
  obtain ⟨n,hg',hn⟩ := ((hg.eventually_le_const (mul_pos hs hp)).and
    (ht.eventually_le_const hs)).exists
  refine ⟨⟨_,pow_pos h₀ n⟩,hp.le,hF,hg',hn,hs',-(n:ℤ),?_⟩
  change (F'.period⁻¹)^n = _
  rw [zpow_neg,zpow_natCast,inv_pow]

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
