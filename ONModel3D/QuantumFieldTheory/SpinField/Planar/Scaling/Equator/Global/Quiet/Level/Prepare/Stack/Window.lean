module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Integral
import Mathlib.Tactic.Linarith

/-! Rotated slabs as Schwartz tests. After taking the slabs sufficiently
thin, sufficiently fine angular sums give tests close to the original
window in uniform norm and supported on a fixed compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack

open Critical Filter MeasureTheory Set Real
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Margin (slabTime slabTime_shrinks slabTime_nonneg slabTest slabTest_compact)
open scoped Matrix Topology ContDiff

/-- A nonnegative test on a bounded part of the open upper half space. -/
structure Window (n : ℕ) (R : ℝ) (f : RealTest) : Prop where
  window : Collision.Window f
  extent : ∀ x, f x ≠ 0 → radius x ≤ R
  gap : ∀ x, f x ≠ 0 → 1 ≤ n * x 0

namespace Window

variable {f : RealTest} {n m : ℕ} {R ε : ℝ} (h : Window n R f)

/-- The horizontal test before rotation. -/
def flatTest (m : ℕ) (θ : ℝ) : RealTest :=
  slabTest m (leaf_smooth (f.smooth ⊤) n θ) (leaf_compact h.extent n θ)

theorem flatTest_window (m : ℕ) (θ : ℝ) : Collision.Window (h.flatTest m θ) :=
  ⟨slabTest_compact _ _ _,fun _ => mul_nonneg (slabTime_nonneg _ _) (leaf_nonneg h.window.2 _ _ _)⟩

include h in
theorem flatTest_inside (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    ∀ q ∈ tsupport (leaf n f θ), 0 < q 1 := by
  have hs : tsupport (leaf n f θ) ⊆ {q | 1 ≤ (n:ℝ) * q 1} :=
    closure_minimal (fun _ hq => leaf_support h.gap hθ hq) (isClosed_le continuous_const (by fun_prop))
  exact fun _ hq => pos_of_mul_pos_right (one_pos.trans_le (hs hq)) n.cast_nonneg

include h in
theorem layer_smooth (m : ℕ) (θ : ℝ) : ContDiff ℝ ∞ (layer m n f θ) := by
  have hg : ContDiff ℝ ∞ (fun y : Point 2 => tiltMatrix (-θ) *ᵥ y) :=
    (Matrix.mulVecLin (tiltMatrix (-θ))).toContinuousLinearMap.contDiff
  exact ((h.flatTest m θ).smooth ⊤).comp hg

include h in
theorem layer_compact (m : ℕ) (θ : ℝ) : HasCompactSupport (layer m n f θ) :=
  (h.flatTest_window m θ).1.comp_homeomorph (tiltPoint (-θ))

/-- The rotated slab as a test on space and time. -/
def test (m : ℕ) (θ : ℝ) : RealTest := (h.layer_compact m θ).toSchwartzMap (h.layer_smooth m θ)

theorem test_apply (m : ℕ) (θ : ℝ) (x : Point 2) : h.test m θ x = layer m n f θ x := rfl

theorem test_rotated (m : ℕ) (θ : ℝ) (x : Point 2) :
    h.test m θ x = h.flatTest m θ (tiltMatrix (-θ) *ᵥ x) := rfl

/-- The angular sum of the rotated tests. -/
def sumTest (m N : ℕ) : RealTest := (π/N) • ∑ i ∈ Finset.range N, h.test m (node N i)

theorem sumTest_apply (m N : ℕ) (x : Point 2) :
    h.sumTest m N x = quad N (fun θ => layer m n f θ x) := by
  simp only [sumTest,quad,smul_apply,sum_apply,test_apply]

theorem sumTest_support (hm : tsupport (slabTime m) ⊆ Metric.ball 0 1)
    (N : ℕ) {x : Point 2} (hx : R+1 < ‖x‖) : h.sumTest m N x = 0 := by
  rw [h.sumTest_apply,quad]
  simp only [fun θ => layer_support h.extent hm n θ x hx,Finset.sum_const_zero,smul_zero]

/-- The uniform norm is independent of the resolution of the angular sum. -/
theorem sumTest_close (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ x, |h.sumTest m N x - f x| ≤ ε := by
  filter_upwards [blend_uniform f.continuous h.window.1 h.gap (half_pos he),
    slabTime_shrinks 1 zero_lt_one] with m h₁ hm
  filter_upwards [quad_uniform (F := layer m n f) (isCompact_closedBall (0 : Point 2) (R+1))
    (layer_continuous f.continuous m n) (half_pos he)] with N h₂ x
  rcases le_or_gt ‖x‖ (R+1) with hx|hx
  · have hh := h₂ x (by rwa [Metric.mem_closedBall,dist_zero_right])
    rw [Real.dist_eq,← h.sumTest_apply] at hh
    exact (abs_sub_le _ (blend m n f x) _).trans ((add_le_add hh (h₁ x)).trans_eq (add_halves ε))
  · have hf : f x = 0 := by
      by_contra hh
      have hl := (Collision.norm_le_radius _).trans (h.extent _ hh)
      linarith only [hl,hx]
    rw [h.sumTest_support hm N hx,hf,sub_zero,abs_zero]
    exact he.le

end Window

variable {Q : FieldLaw 2} {c Δ : ℝ} (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)

/-- The linear map of tests to real readings in the chosen unit. -/
def readLinear : RealTest →ₗ[ℝ] Lp ℝ 2 Q.toMeasure where
  toFun := reading hu
  map_add' f g := by
    rw [← sub_eq_iff_eq_add,reading_sub,add_sub_cancel_right]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [reading_ae hu (r • f),Lp.coeFn_smul r (reading hu f),reading_ae hu f]
      with w hf h₁ h₂
    rw [hf,value_smul,RingHom.id_apply,h₁,Pi.smul_apply,h₂,smul_eq_mul]

theorem Window.sumTest_reading {n : ℕ} {R : ℝ} {f : RealTest} (h : Window n R f) (m N : ℕ) :
    reading hu (h.sumTest m N) = quad N (fun θ => reading hu (h.test m θ)) := by
  change readLinear hu (h.sumTest m N) = _
  rw [Window.sumTest,map_smul,map_sum]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack
