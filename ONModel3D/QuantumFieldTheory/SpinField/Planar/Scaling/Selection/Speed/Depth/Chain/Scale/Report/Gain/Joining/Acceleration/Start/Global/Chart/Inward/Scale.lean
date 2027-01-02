module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the radius on the strong period lattice below a prescribed fraction of reach, simultaneously for every old graph. The choice is Borel and sees no points beyond the clipping radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space)
open Spherical.Projection.Registration (Model)
open Critical (Spacing)
open MeasureTheory
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {g v : Graph}
    {n : ℕ} {A : Finset (Cell n)} {p : Cell n} {d s r : ℝ} {y : Space}

set_option maxHeartbeats 1200000

open Network.Flow.Room
open Spherical.Pressure.Convolution (inventory)
variable {L : Cutoff}

def scale (G : Frame κ) (L : Cutoff) (d : ℝ) (g : Graph) (y : Space) : Spacing :=
  ⟨G.period^G.octave (adaptive L.cloud d g y / L.factor),zpow_pos G.period_pos _⟩

theorem scale_power (G : Frame κ) (L : Cutoff) (d : ℝ) (g : Graph) (y : Space) :
    ∃ a : ℤ, (scale G L d g y).val = G.period^a := ⟨_,rfl⟩

theorem measurable_scale (G : Frame κ) (L : Cutoff) (d : ℝ) :
    Measurable fun z : Graph × Space => scale G L d z.1 z.2 := by
  have hu : Measurable fun z : Graph × Space => G.octave (adaptive L.cloud d z.1 z.2 / L.factor) :=
    G.measurable_octave.comp ((measurable_adaptive L.cloud d).div_const _)
  exact (measurable_of_countable (fun a : ℤ =>
    (⟨G.period^a,zpow_pos G.period_pos a⟩ : Spacing))).comp hu

theorem scale_bounds (G : Frame κ) (hL : 4 ≤ L.factor) (hd : 0 < d) (g : Graph) (y : Space) :
    L.factor*(scale G L d g y).val ≤ adaptive L.cloud d g y ∧
    adaptive L.cloud d g y ≤ L.factor*G.period*(scale G L d g y).val := by
  have hp : 0 < L.factor := by linarith only [hL]
  have hs := octave_bounds G (div_pos (adaptive_pos hd L.cloud g y) hp)
  refine ⟨(le_div_iff₀' hp).mp hs.1,?_⟩
  have he := (div_le_iff₀' hp).mp hs.2.le
  rwa [mul_comm _ G.period,← mul_assoc] at he

theorem scale_small (G : Frame κ) (hL : 4 ≤ L.factor) (hd : 0 < d) (g : Graph) (y : Space) :
    4*(scale G L d g y).val ≤ d :=
  (mul_le_mul_of_nonneg_right hL (scale G L d g y).property.le).trans
    ((scale_bounds G hL hd g y).1.trans (adaptive_le ..))

theorem scale_inventory (h : inventory g = inventory v) (G : Frame κ) (L : Cutoff) (d : ℝ) (y : Space) :
    scale G L d g y = scale G L d v y := by
  apply Subtype.ext
  simp only [scale]
  rw [Cutoff.inventory_radius h]

theorem scale_separate {u : Graph} (h : inventory g = inventory v + inventory u)
    (hf : ∀ i, d ≤ dist y (u.point i)) (G : Frame κ) (L : Cutoff) :
    scale G L d g y = scale G L d v y := by
  apply Subtype.ext
  simp only [scale]
  rw [Cutoff.apart_radius h hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
