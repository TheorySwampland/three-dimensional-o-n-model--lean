module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Avoid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Origin

/-! Read the entire terminal diagram without a further contraction. A single fixed spherical mesh works for every compressed support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (Room)
open Shield.Spectator.Placed (Far)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u w c γ : ℝ} {n j : ℕ}
    {M : Model G} (pole : Atlas.Space) (hz : ‖pole‖ = 1)

set_option maxHeartbeats 1100000

abbrev Fits (M : Model G) (F : Frame κ) (w : ℝ) (n : ℕ) :=
  Room M F w 1 {0} n (Slot.scale G 0)

theorem unit_scale (G : Frame κ) : (Slot.scale G 0).val = 1 := by
  rw [Slot.scale_val,pow_zero,inv_one]

theorem room (hp : F.period = G.period) (hl : F.long = G.long)
    (hg : 2*M.guard ≤ F.protect) (hn : 0 < n) (hw : w < 1/2)
    (h : 2/(n:ℝ)+w ≤ M.radius*(1/(n:ℝ))) : Fits M F w n := by
  refine ⟨hp,hl,hg,hn,⟨0,?_⟩,?_,?_,?_⟩
  · rw [unit_scale,zpow_zero]
  · rw [unit_scale,one_mul]
    linarith only [hw]
  · rwa [unit_scale,one_mul]
  intro i hi
  rw [Finset.mem_singleton.mp hi,norm_zero,mul_zero,add_zero,unit_scale,one_mul]
  linarith only [hw]

theorem fixed (hp : F.period = G.period) (hl : F.long = G.long)
    (hg : 2*M.guard ≤ F.protect) (hr : M.radius = 24) (hw : w < 1/2) :
    Fits M F w 40 ∧ M.radius*(1/((40:ℕ):ℝ)) ≤ 1 ∧ 33*(1/((40:ℕ):ℝ)) ≤ 1 := by
  refine ⟨room hp hl hg (by decide) hw ?_,?_,?_⟩
  · rw [hr]
    norm_num
    linarith only [hw]
  · norm_num [hr]
  norm_num

theorem unchanged (G : Frame κ) (x : Flow.Family) :
    Slot.shrinkBy (Slot.scale G 0) x = x := by
  have he : Slot.scale G 0 = ⟨1,one_pos⟩ := Subtype.ext (unit_scale G)
  rw [he]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => Flow.scale_one _ (x.2 i)))

theorem valid (h : Fits M F w n) (x : Slot.Local F w) :
    M.Valid Atlas.Cell.center (1/(n:ℝ)) (Finset.univ : Finset (Atlas.Cell n))
      (Graph.single pole hz x.val) := by
  have he := h.valid (Support.single 1 x) pole hz
  change M.Valid _ _ _ (Graph.single pole hz (Slot.shrinkBy (Slot.scale G 0) x.val)) at he
  rwa [unchanged] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
