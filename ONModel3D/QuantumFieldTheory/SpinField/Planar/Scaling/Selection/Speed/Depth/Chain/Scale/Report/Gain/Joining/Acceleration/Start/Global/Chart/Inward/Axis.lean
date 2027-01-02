module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Shot

/-! Vary the chart with the actual insertion point. The integral is over the unit sphere, while a single fixed pole defines the Borel extension outside it. -/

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

open Spherical.Projection.Registration (measurable_pool)
open Spherical.Projection.Registration.Patch (pair)
variable {T : Tuning κ} {L : Cutoff} {j : ℕ} {i : Fin G.ends.count}

def normal (y : Space) := if ‖y‖ = 1 then y else Atlas.north

theorem normal_unit (y : Space) : ‖normal y‖ = 1 := by
  unfold normal
  split
  · assumption
  exact Atlas.north_norm

theorem normal_measurable : Measurable normal :=
  Measurable.ite (measurableSet_eq_fun measurable_id.norm measurable_const)
    measurable_id measurable_const

theorem measurable_native (w : Flow.Family) :
    Measurable fun y => Graph.single (normal y) (normal_unit y) w := by
  let f := fun y => (⟨fun _ => normal y,fun _ => normal_unit y⟩ : Graph.Poles w.1)
  have hf : Measurable f := (measurable_pi_iff.mpr (fun _ => normal_measurable)).subtype_mk
  exact (Graph.measurable_assemble w.1).comp
    ((measurable_const (a := w.2)).prodMk hf)

def image (G : Frame κ) (T : Tuning κ) (L : Cutoff) (d : ℝ)
    (i : Fin G.ends.count) (j : ℕ) (g : Graph) (y : Space) : Graph :=
  shoot G T i (scale G L d g y) j (normal y) (normal_unit y)

theorem image_unit (hy : ‖y‖ = 1) :
    image G T L d i j g y = shoot G T i (scale G L d g y) j y hy := by
  unfold image
  have he : normal y = y := ite_eq_left hy
  simp only [he]

def chooseImage (G : Frame κ) (T : Tuning κ) (i : Fin G.ends.count)
    (j : ℕ) (z : ℤ × Space) :=
  shoot G T i ⟨G.period^z.1,zpow_pos G.period_pos z.1⟩ j (normal z.2) (normal_unit z.2)

theorem chooseImage_measurable (G : Frame κ) (T : Tuning κ) (i : Fin G.ends.count)
    (j : ℕ) : Measurable (chooseImage G T i j) := by
  apply measurable_from_prod_countable_right
  intro a
  let r : Spacing := ⟨G.period^a,zpow_pos G.period_pos a⟩
  exact measurable_native (Start.Contact.segment G T (.inr i) (0,r) j)

theorem measurable_image (G : Frame κ) (T : Tuning κ) (L : Cutoff) (d : ℝ)
    (i : Fin G.ends.count) (j : ℕ) :
    Measurable fun z : Graph × Space => image G T L d i j z.1 z.2 := by
  let α : Graph × Space → ℤ × Space := fun z =>
    (G.octave (adaptive L.cloud d z.1 z.2 / L.factor),z.2)
  have ha : Measurable α :=
    (G.measurable_octave.comp
      ((measurable_adaptive L.cloud d).div_const L.factor)).prodMk measurable_snd
  have he : (fun z : Graph × Space => image G T L d i j z.1 z.2) =
      chooseImage G T i j ∘ α := by
    funext x
    rfl
  rw [he]
  exact (chooseImage_measurable G T i j).comp ha

theorem measurable_append :
    Measurable fun z : Graph × Graph => Registration.Patch.union z.1 z.2 := by
  refine measurable_pool.comp
    (show Measurable fun z : Graph × Graph => pair z.1 z.2 from ?_)
  refine measurable_pi_iff.mpr fun b => ?_
  cases b
  · exact measurable_fst
  exact measurable_snd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
