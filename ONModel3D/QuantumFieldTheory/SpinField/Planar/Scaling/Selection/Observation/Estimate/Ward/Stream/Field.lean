module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Soft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Coefficient

/-! # The compact smooth velocity has the exact lattice derivative -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology ContDiff

variable {F : Difference.Tensor}

def extend (a : Spacing) (M : ℕ) (F : Difference.Tensor) : Stokes.Potential :=
  fun i j => Discrete.Cover.Interpolation.extend a M (physical a F i j)

def field (a : Spacing) (M : ℕ) (F : Difference.Tensor) : Point 2 → Point 2 :=
  Flux.field (Stokes.velocity (extend a M F))

theorem physical_diff (a : Spacing) (F : Difference.Tensor) (i j k : Fin 3) :
    diff a k (physical a F i j) = delta k (F i j) := by
  funext y
  have ha : 0 < a.val := a.property
  change a.val⁻¹ / 2 * (2*a.val*F i j (y+axisStep k) - 2*a.val*F i j (y-axisStep k)) =
    F i j (y+axisStep k) - F i j (y-axisStep k)
  field_simp

theorem differential (a : Spacing) (F : Difference.Tensor) (hy : y ∈ box M) (i b : Fin 3) :
    fderiv ℝ (Stokes.velocity (extend a M F) i) (point a y) (Pi.single b 1) =
      diff a b (curl F i) y := by
  rw [Stokes.differential_velocity]
  simp only [extend,Discrete.Cover.Interpolation.hessian a _ hy,physical_diff]
  simp only [diff,curl,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  ring

theorem Affine.velocity (hf : Affine a H z F) (hz : z ∈ box (M/4))
    (ho : 8*H ≤ M) (hH : 16 ≤ H) {p : Point 2} (hp : ‖p-point a z‖ ≤ a.val * H / 2) :
    field a M F p = point a z := by
  have he (i j k : Fin 3) :
      fderiv ℝ (extend a M F i j) p (Pi.single k 1) = slope a z i j k := by
    obtain ⟨b,hb⟩ := hf.physical_eq i j
    exact Discrete.Cover.Interpolation.affine hz ho hH hb hp k
  funext i
  change Stokes.velocity (extend a M F) i p = _
  rw [Stokes.velocity_apply]
  simp only [he,slope_curl]

theorem Affine.flat (hf : Affine a H z F) (hz : z ∈ box (M/4))
    (ho : 8*H ≤ M) (hH : 16 ≤ H) :
    Flux.Flat (field a M F) (point a z) (a.val * H / 4) (point a z) := by
  intro p hp
  have ha : 0 < a.val := a.property
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : ‖p-point a z‖ < a.val * H / 2 :=
    hp.trans_lt (by linarith only [mul_pos ha hH'])
  have hc : Continuous (fun q => ‖q-point a z‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_le_const hh] with q hq
  exact hf.velocity hz ho hH hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
