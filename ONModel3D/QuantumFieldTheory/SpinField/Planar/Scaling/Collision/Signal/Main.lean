module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Main.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Raw

/-! In each remote allocation the two replica lengths add up to the
same total. The corresponding power of the remote two-point unit
therefore cancels against the normalization of the full reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (combine)
open Collision.Coupled (product)
open Replica.Free (Legs)

private theorem combine_mul (e : Bool) (k : ℕ) (v : ℝ × ℝ) (c : ℝ) (F : ℕ → ℕ → ℝ) :
    combine e k v (fun i j => c * F i j) = c * combine e k v F := by
  unfold combine
  ring

private theorem product_mul (k : ℕ) (v w : ℝ × ℝ) (c : ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    product k v w (fun i j p q => c * F i j p q) = c * product k v w F := by
  simp only [product, combine_mul]

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem field_empty_at (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (Γ : Ring.Gauge) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.field ν z Stack.empty k R v w a P N =
      Projection.unitAt Γ R k * contract k v w (bareAt ν z Γ R a P N) := by
  rw [field_draw, contract, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / (2:ℝ)^(2*(k+2))) (Finset.sum_congr rfl fun l hl => ?_)
  have he : l + (2*(k+2)-l) = 2*(k+2) :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  simp only [draw_empty_at hν z Γ hr, he, product_mul, Projection.unitAt, couple]
  exact mul_left_comm _ _ _

theorem main_eq_at (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (Γ : Ring.Gauge) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.mainAt ν z Γ Stack.empty k R v w a P N =
      Projection.coefficient k * contract k v w (bareAt ν z Γ R a P N) := by
  rw [Projection.mainAt, Projection.scaleReading, field_empty_at hν z Γ hr, ← mul_assoc,
    div_mul_cancel₀ _ (Projection.unit_pos_at Γ hr k).ne']

theorem field_empty (h : Regular ν z Δ) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.field ν z Stack.empty k R v w a P N =
      Projection.unit Δ R k * contract k v w (bare ν z Δ R a P N) :=
  field_empty_at h.free z (Ring.homogeneous Δ) hr k v w a P N

theorem main_eq (h : Regular ν z Δ) {R : ℝ} (hr : 0 < R)
    (k : ℕ) (v w : ℝ × ℝ) (a : Stage) (P N : Legs) :
    Projection.main ν z Δ Stack.empty k R v w a P N =
      Projection.coefficient k * contract k v w (bare ν z Δ R a P N) :=
  main_eq_at h.free z (Ring.homogeneous Δ) hr k v w a P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
