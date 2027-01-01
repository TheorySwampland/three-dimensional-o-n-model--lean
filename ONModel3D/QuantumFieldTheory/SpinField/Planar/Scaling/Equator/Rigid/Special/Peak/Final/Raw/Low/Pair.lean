module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two compactly supported families on distinct charts. Vary the
operator and the probe separately, measuring each in the common
space of local tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open Equator.Quiet.Profile.Insertion (Frame)
open scoped BoundedContinuousFunction ContDiff

variable {P T : Tile} {B D A E : ℝ} {p : Point 2} {X Y : Tile.Family}
    {F : Frame} {w : Source.Lattice.Window} {W Z : Point 2 → ℝ}

abbrev Functional := (Point 2 →ᵇ ℝ) →L[ℝ] ℝ

def Fee (B : ℝ) (p : Point 2) (R : Point 2 → Functional) (A : ℝ) :=
  ∀ x : Point 2, ‖x‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ, Final.Moment.Test B p g →
    |jet R 6 x g| ≤ A

theorem difference_sensor (e : P.Regular B L p) (f : T.Regular B L p)
    (hD : 0 < D) (h : ∀ z : Point 2, ‖z‖ ≤ 1 → Final.Moment.Test B p
      (fun w => (P.test z w/P.factor - T.test z w/T.factor)/D))
    {R : Point 2 → Functional} (hr : Axis.Operator.Response (jet R))
    (hc : Fee B p R C) :
    |∫ x, R x (e.vector x-f.vector x)| ≤ 8*(C*D) := by
  refine (Tile.Regular.price_of_test hr (e.difference f) (inv_pos.mpr hD) ?_ hc).trans_eq ?_
  · intro z hz
    convert h z hz using 1
    funext y
    change D⁻¹ * (∫ x, Axis.ramp x z • (e.vector x-f.vector x)) y = _
    simp only [smul_sub]
    rw [integral_sub (Axis.Operator.kernel_integrable e.operator_kernel z)
      (Axis.Operator.kernel_integrable f.operator_kernel z)]
    change D⁻¹ * ((∫ x, Axis.ramp x z • e.vector x) y -
      (∫ x, Axis.ramp x z • f.vector x) y) = _
    rw [e.average,f.average]
    ring
  rw [div_inv_eq_mul]

theorem paired (e : P.Regular B L p) (f : T.Regular B L p)
    (hD : 0 < D) (h : ∀ z : Point 2, ‖z‖ ≤ 1 → Final.Moment.Test B p
      (fun w => (P.test z w/P.factor - T.test z w/T.factor)/D))
    (hE : 1 ≤ E) (he : Tile.TestBound L E)
    (r : P.Reader F w ε W X) (r' : T.Reader F w ε Z Y)
    (i : Fin 3) (hc : Fee B p (Y i) C) (ha : Fee B p (X i-Y i) A) :
    |(∫ x, X i x (e.vector x)) - ∫ x, Y i x (f.vector x)| ≤
      8*A*P.toll B E/P.factor + 8*(C*D) := by
  have hd : Axis.Operator.Response (jet (X i-Y i)) :=
    jet_response (R := X i-Y i) ((r.smooth i).sub (r'.smooth i)) fun x hx => by
      have ht : 1/8 ≤ ‖x‖ := (by norm_num : (1:ℝ)/8 ≤ 1).trans hx.le
      rw [Pi.sub_apply,r.supported i ht,r'.supported i ht]
      ext g
      rw [_root_.sub_apply]
      change (0:ℝ) - 0 = 0
      exact sub_zero _
  have hi := e.price hE he hd ha
  have hj := difference_sensor e f hD h (r'.response i) hc
  have hy : Integrable (fun x => Y i x (e.vector x)) := by
    apply ((r'.smooth i).continuous.clm_apply e.vector_continuous).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro (isCompact_closedBall (0:Point 2) 1) fun y hy => by
      rw [e.vector_zero (le_of_not_ge (by
        simpa only [mem_closedBall,dist_zero_right] using hy)),map_zero]
  simp only [jet_zero,Pi.sub_apply,_root_.sub_apply] at hi
  simp only [map_sub] at hj
  rw [integral_sub (r.integrable_pair e i) hy] at hi
  rw [integral_sub hy (r'.integrable_pair f i)] at hj
  exact (abs_sub_le _ _ _).trans (add_le_add hi hj)

theorem comparison (e : P.Regular B L p) (f : T.Regular B L p)
    (hD : 0 < D) (h : ∀ z : Point 2, ‖z‖ ≤ 1 → Final.Moment.Test B p
      (fun w => (P.test z w/P.factor - T.test z w/T.factor)/D))
    (hE : 1 ≤ E) (he : Tile.TestBound L E)
    (r : P.Reader F w ε W X) (r' : T.Reader F w ε Z Y)
    (hw : P.Clear W) (hz : T.Clear Z)
    (hc : ∀ i, Fee B p (Y i) C) (ha : ∀ i, Fee B p (X i-Y i) A) :
    |(∫ x, P.portion F w ε W x) - ∫ x, T.portion F w ε Z x| ≤
      3*(8*A*P.toll B E/P.factor + 8*(C*D)) := by
  unfold Tile.portion
  rw [r.integral e hw,r'.integral f hz,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => paired e f hD h hE he r r' i (hc i) (ha i)).trans_eq
    (by simp [mul_add])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
