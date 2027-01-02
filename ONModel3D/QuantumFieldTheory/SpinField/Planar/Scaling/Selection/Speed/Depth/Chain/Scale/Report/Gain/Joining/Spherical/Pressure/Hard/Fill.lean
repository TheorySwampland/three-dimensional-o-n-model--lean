module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Inject
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Site
import Mathlib.Tactic.Positivity

/-! Exact embedding of singleton arrays in a pressure layer. This
preserves the supremum norm and every real spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Pressure.Grid
open scoped Classical

variable {n b : ℕ} {A : ℝ} (ha : 0 ≤ A)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def port (n : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Canvas.Port (fun _ : Finset (Cell n) => W) W 1 where
  pack _ := ContinuousLinearEquiv.refl ℝ W
  left _ := ContinuousLinearMap.norm_id_le
  right _ := ContinuousLinearMap.norm_id_le

def fill (n : ℕ) (ha : 0 ≤ A) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (Cell n → W) →L[ℝ] Body n ha W :=
  (canvas n ha).put (fun _ => W) (port n W)

theorem fill_apply (u : Cell n → W) : fill n ha W u = ∑ j, put ha {j} (u j) :=
  (canvas n ha).put_apply (fun _ => W) (port n W) u

theorem fill_one (u : Cell n → W) (j : Cell n) :
    Record.coordinate {j} (fill n ha W u) = u j :=
  (canvas n ha).read_one (fun _ => W) (port n W) u j

theorem fill_many (u : Cell n → W) {i : Finset (Cell n)} (hi : ∀ j, i ≠ {j}) :
    Record.coordinate i (fill n ha W u) = 0 :=
  (canvas n ha).read_many (fun _ => W) (port n W) u hi

theorem fill_norm (u : Cell n → W) : ‖fill n ha W u‖ = ‖u‖ := by
  have h := (canvas n ha).norm_put (fun _ => W) (port n W) zero_le_one
  have h' := (canvas n ha).norm_get (fun _ => W) (port n W) zero_le_one
  refine le_antisymm (((fill n ha W).le_of_opNorm_le h u).trans_eq (one_mul _)) ?_
  refine le_trans ?_ (((canvas n ha).get (fun _ => W) (port n W)).le_of_opNorm_le h'
    (fill n ha W u) |>.trans_eq (one_mul _))
  rw [fill,Canvas.retract]

theorem fill_weight (u : Cell n → W) (r : Cell n → ℝ) :
    (canvas n ha).change (fun _ => W) r (fill n ha W u) =
      fill n ha W (fun i => Real.exp (r i) • u i) :=
  (canvas n ha).put_change (fun _ => W) (port n W) r u

theorem fill_odd (u : Cell n → W) (f : W →L[ℝ] W) (h : ∀ i, f (u i) = -u i) :
    (canvas n ha).act ℝ ℝ (fun _ => f) (fill n ha W u) = -fill n ha W u := by
  rw [fill_apply,map_sum,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [put,Canvas.send_act,h,map_neg]

theorem fill_step (u : Cell (n*b) → W) (hb : 0 < b)
    (L : Body (n*b) ha W →L[ℝ] Body n ha W)
    (T : Cell (n*b) → W →L[ℝ] W)
    (h : ∀ i, L (put ha {i} (u i)) = put ha {Cell.parent hb i} (T i (u i))) :
    L (fill (n*b) ha W u) = fill n ha W (fun j => ∑ i : Cell.Digit b,
      T (Cell.child j i) (u (Cell.child j i))) := by
  rw [fill_apply,map_sum,fill_apply]
  conv_lhs => rw [← Equiv.sum_comp (Cell.split n b),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  change L (put ha {Cell.child j i} (u (Cell.child j i))) = _
  rw [h,Cell.parent_child]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
