module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The word and its image have the same number of unmarked
legs. The fixed change in gap density is absorbed in the chosen
local price. -/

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

theorem unmarked {w : Flow.Family} (hw : Plain w) : count w.2 = 0 :=
  Finset.sum_eq_zero fun i _ => hw i

theorem plain (h : Anchor v) (ρ : Spacing) {w : Flow.Family} (hw : Plain w) :
    Plain (realize h ρ w).word := fun i => (marks h ρ w i).trans (hw i)

structure Price (M : Model F) (F' : Frame κ) (C ε : ℝ) : Prop where
  ratio : F.ratio.val = F'.ratio.val
  cost : M.cost ≤ C
  loss : 32^3*M.loss ≤ ε

namespace Price

variable (e : Price M F' C ε) (h : Anchor v) {w : Flow.Family}

include e in
theorem bound (hr : ρ.val ≤ 1/4) (hs : 0 ≤ s) (hs' : s ≤ 1/8) (hk : 16*s ≤ ρ.val)
    (hw : ∀ i, radius (w.2 i).center ≤ 4) (hp : Plain w) :
    M.price s (realize h ρ w) ≤ Micro.tariff F' C ε w := by
  have hg := gap_le h hr hs hs' hk hw
  have ht := mul_le_mul_of_nonneg_left hg (gapRate_pos F.ratio.val).le
  have hm := M.loss_pos
  have hn : 0 ≤ Slot.size F' w := by
    have hu : 0 ≤ gaps w.2 2 := Volume.nonneg ..
    have := gapRate_pos F'.ratio.val
    unfold Slot.size
    positivity
  have he : Model.extent F (realize h ρ w) s ≤ 32^3 * Slot.size F' w := by
    rw [Model.extent,Slot.size,unmarked hp,unmarked (plain h ρ hp),← e.ratio]
    change 1+(w.1:ℝ)+((0:ℕ):ℝ)+_ ≤ _
    push_cast
    linarith only [ht,Nat.cast_nonneg (α := ℝ) w.1]
  rw [Model.price,unmarked (plain h ρ hp),pow_zero,mul_one,Micro.tariff]
  refine mul_le_mul (pow_le_pow_left₀ M.cost_pos.le e.cost w.1)
    (exp_le_exp.mpr ?_) (exp_pos _).le (pow_nonneg (M.cost_pos.le.trans e.cost) _)
  linarith only [mul_le_mul_of_nonneg_left he hm.le,mul_le_mul_of_nonneg_right e.loss hn]

end Price

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
