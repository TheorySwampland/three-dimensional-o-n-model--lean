module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Action
import Mathlib.Tactic.Linarith

/-! Norm control on a dense list of physical vectors is enough to
control every representative in the real disk frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested_le toWhole)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity (chosen)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State embed)
open Positive.Disk.Cone (Realizes Member)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}
    {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht} {v w : ℕ → State} {x y : P.E}

theorem represented (c : Coordinates (P := P) hν hW ht F j) (x : P.E) :
    ∃ v, Realizes F v x := by
  let u := chosen ht (toWhole hν hW ht (j x))
  refine ⟨fun i => row hν (u.val i),tendsto_const_nhds.congr fun i => ?_⟩
  rw [← c.distance,realRows_apply]
  exact (dist_self _).symm

theorem distances (hv : Realizes F v x) (hw : Realizes F w y) :
    Tendsto (fun i => dist (v i) (w i)) U (𝓝 (dist x y)) := by
  have h : Realizes F (fun i => v i - w i) (x-y) := by
    have he := Tendsto.add hv hw
    rw [zero_add] at he
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he
    rw [map_sub,map_sub,dist_eq_norm,sub_sub_sub_comm,dist_eq_norm,dist_eq_norm]
    exact norm_sub_le ..
  simpa only [LinearIsometry.norm_map,dist_eq_norm] using h.norm

theorem close (hv : Realizes F v x) (hd : Tendsto (fun i => dist (w i) (v i)) U (𝓝 0)) :
    Realizes F w x := by
  have he := hd.add hv
  rw [zero_add] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he
  refine (dist_triangle _ (embed (v i)) _).trans ?_
  rw [LinearIsometry.dist_map]

private theorem contracts (A : State →L[ℝ] State) (hA : ‖A‖ ≤ 1) (x y : State) :
    dist (A x) (A y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (A.le_of_opNorm_le hA _).trans_eq (one_mul _)

theorem by_density (z : ℕ → P.E) (hz : DenseRange z) (u : ℕ → ℕ → State)
    (hu : ∀ k, Realizes F (u k) (z k)) {A B : ℕ → State →L[ℝ] State}
    (ha : ∀ i, ‖A i‖ ≤ 1) (hb : ∀ i, ‖B i‖ ≤ 1)
    (he : ∀ k, Tendsto (fun i => dist (A i (u k i)) (B i (u k i))) U (𝓝 0))
    (hv : Member F v) :
    Tendsto (fun i => dist (A i (v i)) (B i (v i))) U (𝓝 0) := by
  obtain ⟨x,hx⟩ := hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := hz.exists_dist_lt x (show 0 < ε/4 by linarith)
  filter_upwards [(distances hx (hu k)).eventually_lt_const hk,
    (he k).eventually_lt_const (half_pos hε)] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  have ht := (dist_triangle (A i (v i)) (A i (u k i)) (B i (v i))).trans
    (add_le_add (contracts _ (ha i) _ _) ((dist_triangle _ (B i (u k i)) _).trans
      (add_le_add le_rfl (contracts _ (hb i) _ _))))
  rw [dist_comm (u k i)] at ht
  linarith only [ht,hi,hi']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
