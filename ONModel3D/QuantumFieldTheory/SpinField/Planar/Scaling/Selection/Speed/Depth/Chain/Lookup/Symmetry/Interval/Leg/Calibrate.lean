module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Calibrate the physical coefficient on the actual probe, whose
support contains the origin. Excising that point changes neither
the limiting integrated mass nor the limiting field vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Filter Stress
open Selection.Letter.Packet.Field.Radial (System)
open Depth.Radial.Magnetic.Spin (leg leg_pair leg_interior)
open Recovery.Layer.Match
open QFTInfra.Foundation (Point)
open Stress.Shear.Net.Law (excise excise_compact excise_support excise_avoids
  excise_eventually excise_le color_tendsto approximates_excise)
open scoped Topology

variable {Q μ : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} (s : System Q Δ)

private theorem punctured (i : Fin 2) (hp : HasCompactSupport ⇑ψ) (hz : 0 ∉ tsupport ⇑ψ)
    (hr : ∀ y ∈ tsupport ⇑ψ, Critical.Interaction.radius y < ball.val) :
    amplitude s i (leg s i ψ) = ∫ y, ψ y := by
  have he := read_local s ⟨leg s i ψ,leg_interior s i hp hz hr⟩
  rw [amplitude_eq,show read s (leg s i ψ) = _ from he,leg_pair s i hp hz hr i,
    ite_eq_left rfl,weight,Real.rpow_neg ball.property.le,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ball.property Δ).ne']

theorem calibrate (hp : Pack.Probe μ ψ) (i : Fin 2) :
    amplitude s i (leg s i ψ) = ∫ y, ψ y := by
  let f (j : ℕ) := excise 0 j ψ hp.compact
  have hf : Tendsto (fun j => leg s i (f j)) atTop (𝓝 (leg s i ψ)) :=
    color_tendsto s.regular.products s.moments (fun _ : Fin 1 => i)
      (x := 0) (g := fun j _ => f j) (f := fun _ => ψ) (fun _ => approximates_excise hp.compact)
  have hs : tsupport ⇑ψ ⊆ Metric.closedBall 0 (1/2) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hy (hp.interior y h)
  have hr (j : ℕ) (y : Point 2) (hy : y ∈ tsupport ⇑(f j)) :
      Critical.Interaction.radius y < ball.val := by
    have h := hs (excise_support 0 j ψ hp.compact hy)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact (Collision.Ring.radius_le_two_norm y).trans_lt (by change 2 * ‖y‖ < 2; linarith only [h])
  have ht : Tendsto (fun j => ∫ y, f j y) atTop (𝓝 (∫ y, ψ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |ψ y|)
      (fun j => (f j).continuous.aestronglyMeasurable) ψ.integrable.abs
      (fun j => .of_forall fun y => (Real.norm_eq_abs _).trans_le
        (excise_le 0 j ψ hp.compact y)) ?_
    filter_upwards [volume.ae_ne (0 : Point 2)] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [excise_eventually hy ψ hp.compact] with j hj using hj.symm
  refine tendsto_nhds_unique (((amplitude s i).continuous.tendsto _).comp hf) ?_
  exact ht.congr fun j => (punctured s i (excise_compact _ _ _ _) (excise_avoids _ _ _ _) (hr j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
