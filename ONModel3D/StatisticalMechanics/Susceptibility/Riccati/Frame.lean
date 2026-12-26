module

public import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Loss
public import ONModel3D.StatisticalMechanics.Susceptibility.Third.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Derivative
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The finite graph estimate on a homogeneous frame. The uniform control is
needed only when the sum of the transverse square roots is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open Probe (row_deriv continuous_row)
open ExternalField.Decay (continuous_coord abs_coord_le)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {d h : ℝ} (A : Frame N V E d)

def matrix (x y : V) (s : ℝ) := A.defect (fun _ => s) x y

theorem matrix_flow (he : ∀ x y t, roots (matrix A) x t = roots (matrix A) y t) :
    Flow (matrix A) where
  nonneg x y _ := Probe.defect_nonneg A _ x y
  diff x y := Third.differentiable A x y
  equal := he
  triangle x y _ ht := Third.bound A ht x y

theorem matrix_roots (x : V) (h : ℝ) :
    roots (matrix A) x h ≤ 2 * ∑ y, Real.sqrt (A.T (fun _ => h) x y) := by
  rw [roots, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  refine (Real.sqrt_le_sqrt (Probe.defect_le_double A (fun _ => h) x y)).trans ?_
  rw [Real.sqrt_mul zero_le_two]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩

theorem row_le (x : V) (hh : 0 < h) : Probe.row A 1 x h ≤ 1 / h := by
  rw [le_div_iff₀ hh, mul_comm, ← Probe.m_row]
  exact LayerBridge.Capacity.mean_le (Probe.continuous_action A _) (continuous_coord x _)
    fun σ => (abs_le.mp (abs_coord_le x _ σ)).2

theorem row_derivative (x : V) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (Probe.row A 1 x) (-(∑ y, matrix A x y s) / s) s := by
  have he : s • (1 : V → ℝ) = fun _ => s := funext fun _ => mul_one _
  simpa only [Probe.loss, he, Pi.one_apply, one_mul, matrix] using row_deriv A 1 x hs

/-- A small transverse square-root sum at h forces a uniform bound at zero. -/
theorem frame_bound (he : ∀ x y t, roots (matrix A) x t = roots (matrix A) y t)
    (x : V) (hh : 0 < h)
    (hs : h * ∑ y, Real.sqrt (A.T (fun _ => h) x y) < 1 / 4) :
    Probe.row A 1 x 0 ≤ 1 / h + (h ^ 2)⁻¹ := by
  have h1 : h * roots (matrix A) x h < 1 / 2 := by
    have hg := mul_le_mul_of_nonneg_left (matrix_roots A x h) hh.le
    linarith only [hs, hg]
  have hb := (matrix_flow A he).control x hh h1 (continuous_row A 1 x) (row_derivative A x)
  exact hb.trans (add_le_add (row_le A x hh) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
