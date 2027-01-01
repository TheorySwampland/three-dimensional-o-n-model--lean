module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Slice
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep a quadratic gain at the short end and an integrable gain at arbitrary curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

def Small (F : Frame) (w : Window) (n σ C : ℝ) :=
  ∀ y : Point 2, ‖y‖ ∈ Icc (exp (-n)) 1 → ∀ v ∈ Icc 0 (log (D σ y)),
    |Seam.k F w v σ y| ≤ C*(1+σ)^(1/4:ℝ)*‖y‖^(-(4:ℝ))

theorem period (hσ : 0 ≤ σ) (x : Point 2) :
    log (D σ x) ∈ Icc 0 (σ*‖x‖^2) := by
  refine ⟨log_nonneg (le_add_of_nonneg_right (Q_nonneg hσ x)),
    (log_le_sub_one_of_pos (D_pos hσ x)).trans ?_⟩
  rw [D,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (quadratic_norm x) hσ

theorem period_power (hσ : 0 < σ) (x : Point 2) :
    log (D σ x) ≤ 2*σ^(5/8:ℝ)*‖x‖^(5/4:ℝ) := by
  have hp := Q_nonneg hσ.le x
  have h₀ : (0:ℝ) < 5/8 := by norm_num
  have hi := log_le_sub_one_of_pos (rpow_pos_of_pos (D_pos hσ.le x) (5/8:ℝ))
  rw [Real.log_rpow (D_pos hσ.le x)] at hi
  have he := Real.rpow_add_le_add_rpow zero_le_one hp h₀.le (by norm_num)
  rw [one_rpow] at he
  have hh := rpow_le_rpow hp (mul_le_mul_of_nonneg_left (quadratic_norm x) hσ.le) h₀.le
  rw [mul_rpow hσ.le (sq_nonneg _),← rpow_natCast,← rpow_mul (norm_nonneg _),
    show ((2:ℕ):ℝ)*(5/8) = 5/4 by norm_num] at hh
  unfold D at hi ⊢
  linarith only [hi,he,hh,rpow_nonneg hp (5/8:ℝ)]

theorem Small.short (h : Small F w n σ C) (hc : 0 ≤ C) (hσ : 0 < σ)
    (hx : ‖x‖ ∈ Icc (exp (-n)) 1) :
    |piece F w 0 σ x| ≤ C*(1+σ)^(1/4:ℝ)*σ*‖x‖^(-(2:ℝ)) := by
  have ht := period hσ.le x
  have hp := (exp_pos _).trans_le hx.1
  unfold piece
  simp only [add_zero]
  refine (duration_bound ht.1 (h x hx)).trans
    ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq ?_)
  rw [rpow_neg hp.le,rpow_neg hp.le,Real.rpow_two,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
