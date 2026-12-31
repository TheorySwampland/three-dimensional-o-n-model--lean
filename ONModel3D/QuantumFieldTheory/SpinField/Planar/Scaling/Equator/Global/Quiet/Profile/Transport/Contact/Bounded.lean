module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Wall
import Mathlib.Tactic.Positivity

/-! The marked residual is a bounded observable on each
fixed lattice. This lets us add the annular replacement
inside the free prediction seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}
open Rigid.Special.Source.Flux (layer_price)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
variable {r : ℕ} {P C H B e : ℝ} {X Y : Observable} {s : Stream i}
open Insertion (Located SensorWall)
open Rigid.Special.Source.Insertion (point_bounded)
open Equator.Peak.Wall (terminal)
open Selection.Speed (error)
open Real (log)
open Filter
variable {ξ L M d J : ℝ} {x : Point 2} {ν : Grid.Law} {V : ℝ → Raw}

open Response

theorem smoothed_bounded (z : Spacing → Spacing) (n : ℕ) (d : Fin 2)
    (f : RealTest) (hf : HasCompactSupport ⇑f) :
    IsBoundedObservable (smoothed z n d f hf 0) := by
  let w := Smoothing.sampled (mesh n) f hf 0
  have hc := Probe.continuous_slice
    (Probe.sample_continuous z (mesh n) (Smoothing.sampled_compact (mesh n) f hf 0)) 0
  have he : smoothed z n d f hf 0 =
      Probe.sample z (mesh n) w 0 ∘ Equator.Trace.Source.Local.Report.External.color d := by
    funext σ
    simp only [Function.comp_apply,Probe.sample,sub_zero]
    rfl
  rw [he]
  exact .of_continuous (hc.comp (Equator.Trace.Source.Local.Report.External.color d).continuous)

theorem offset_bounded (hX : IsBoundedObservable X) (z : Spacing → Spacing)
    (n : ℕ) (i : Fin 3) (d : Fin 2) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    IsBoundedObservable (offset X z n i d f hf 0) := by
  rw [offset,← neg_one_smul ℝ]
  exact ((smoothed_bounded ..).smul _).sub (hX.mul (smoothed_bounded ..))

theorem marked_bounded (hρ : 0 < F.ρ) (z : Spacing → Spacing)
    (hU : Located F.ν U F.t u B) (n : ℕ) (x : Point 2) (i : Fin 3) :
    IsBoundedObservable (derivative F x i - translation F n i U * F.point x) := by
  have hm : IsBoundedObservable ((stream i).read n U) := by
    let T := Linear.strain n (stream i).P
    have hb (a) : IsBoundedObservable (fun σ => contraction (T a) (U σ)) := by
      have he : (fun σ => contraction (T a) (U σ)) =
          ∑ l, ∑ j, T a l j • (fun σ => U σ l j : Observable) := by
        funext σ
        simp only [contraction,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [he]
      exact .finsetSum _ (fun l => .finsetSum _ (fun j => (hU.scalar l j).bounded.smul _) _) _
    exact .finsetSum _ (fun a => (hb a).translate a) _
  rw [translation,offset_eq hρ z]
  exact (offset_bounded hm _ _ _ _ _).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
