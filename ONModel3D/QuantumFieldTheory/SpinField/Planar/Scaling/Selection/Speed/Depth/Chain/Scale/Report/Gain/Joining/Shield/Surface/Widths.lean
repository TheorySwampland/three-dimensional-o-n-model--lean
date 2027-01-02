module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Power
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! One pair of fees works before the marked support and the mesh have been selected. The selected mesh also fits the physical analytic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}

open Filter
open scoped Topology
variable {o : F.Tables} {l : Grade.Gain F o} {η : Wide}

def entryWidth : Wide := ⟨1/327680,by norm_num,by norm_num⟩

def terminalWidth : Wide := ⟨1/10,by norm_num,by norm_num⟩

theorem entry_positive : 0 < entryWidth.val := by
  change (0:ℝ) < 1/327680
  norm_num

theorem widths : 32^3*entryWidth.val ≤ terminalWidth.val := by
  change (32:ℝ)^3 * (1/327680) ≤ 1/10
  norm_num

theorem Room.reserve (h₁ : G.period = F.period) (h₂ : G.long = F.long)
    (hp : 64*M.guard*F.period ≤ G.protect) (hm : M.radius = 24)
    (hmark : M.mark = Spherical.Mixed.Magnetic.mark l η)
    (hc : M.cost ≤ G.cost) (hη : η.val ≤ 1/100)
    (X : Finset Site) (r : ℝ) (hu : u ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∃ n, Room M G u r X n (Slot.scale F j) ∧
      Budget M G n (Slot.scale F j) entryWidth terminalWidth l.a ∧
      M.radius*(1/(n:ℝ)) ≤ 1 := by
  have hg : 2*M.guard ≤ G.protect := by
    refine le_trans ?_ hp
    have he := le_mul_of_one_le_right
      (mul_nonneg (show (0:ℝ) ≤ 64 by norm_num) (zero_le_one.trans M.guard_pos)) F.period_gt.le
    linarith only [he,M.guard_pos]
  have he : η.val + entryWidth.val ≤ terminalWidth.val := by
    change η.val + 1/327680 ≤ 1/10
    linarith only [hη]
  have hr : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.ratio.property).le
    (inv_lt_one_of_one_lt₀ hr)
  filter_upwards [Room.choose h₁ h₂ hg (by rw [hm]; norm_num) hmark hc widths he X r hu,
    ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with j hj hk
  obtain ⟨n,h,b⟩ := hj
  refine ⟨n,h,b,?_⟩
  have hp' := b.cells
  rw [Slot.scale_val,← inv_pow] at hp'
  rw [hm]
  linarith only [hp',hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
