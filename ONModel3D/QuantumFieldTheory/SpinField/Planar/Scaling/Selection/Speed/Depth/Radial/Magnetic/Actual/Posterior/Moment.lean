module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
import Mathlib.Tactic.Positivity

/-! Rapid agreement of readings in ordinary moments implies
convergence in every weighted layer seminorm when the approximants
are supported on their observation boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Insertion
open Meet.Restart.Layer (potential)

open Moment (size)
open Letter.Period.Local.Control (size_sub)

theorem close_size {u : ℕ → regular hk} {f : regular hk}
    (hu : ∀ n, Supported (box n) (u n)) (hc : Close u (fun _ => f))
    (a p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun n => size hk a p (u n - f).val) atTop (𝓝 0) := by
  have hf := crop_close hk f (D := 1) (r := id) (.of_forall fun n => by simp)
  have hl := ((hc.trans hf.symm) p hp (a+1)).tendsto_atTop_zero.const_mul (4 * 2^a)
  have ht : Tendsto (fun n : ℕ => size hk (1+a) p f.val / (n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hl
  have ha := hl.add ht
  rw [add_zero] at ha
  refine squeeze_zero (fun _ => Moment.size_nonneg ..) (fun n => ?_) ha
  have hs : Supported (cubes.box (n+1)) (u n - crop hk n f) :=
    (hu n).sub ((source hk).localize_large (show box n ⊆ box n from le_rfl) f.val)
  have hb := size_sub a hp (u n - crop hk n f) (f - crop hk n f)
  rw [sub_sub_sub_cancel_right] at hb
  refine hb.trans (add_le_add (Variation.local_size hp hs) ?_)
  rw [le_div_iff₀' (by positivity : (0:ℝ) < n+1)]
  simpa only [Orbit.weight,pow_one] using Magnetic.Word.Exterior.crop_bound f n 1 a hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
