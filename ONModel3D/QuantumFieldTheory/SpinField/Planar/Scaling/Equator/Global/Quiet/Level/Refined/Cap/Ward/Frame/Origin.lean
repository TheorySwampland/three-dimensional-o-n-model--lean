module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Displace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Spatial invariance in a physical marked disk gives the exact
equality of readings after moving to any enclosing chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ b : ℝ} {R : Spacing}
open Cayley (transform Far)
open Evolution (Source)
open scoped Classical Matrix
open Pose (near)
variable {d : Scalar.Law Q c Δ} {W : Test Q c → ℂ} {w : ℂ} {D : ℝ}

def Fixed (d : Scalar.Law Q c Δ) (W : Test Q c → ℂ) (w : ℂ) (D : ℝ) : Prop :=
  ∀ z : ℂ, ∀ {v : ℝ}, ∀ hv : 0 < v, v^2+D^2 = ‖z-w‖^2 →
    ∀ f : Test Q c, W (f.circle d z hv) = W f

def carry (d : Scalar.Law Q c Δ) (w : ℂ) (hD : 0 < D) (i : Fin 3)
    (ha : 1 < a) (f : Test Q c) :=
  f.circle d (w + D • mark i a) (mul_pos hD (radius_pos ha))

theorem carry_fixed (h : Fixed d W w D) (hD : 0 < D) (i : Fin 3) (ha : 1 < a)
    (f : Test Q c) :
    W (carry d w hD i ha f) = W f := by
  apply h
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hD,
    mul_pow,mul_pow,mark_sq,radius_id ha]
  ring

theorem carry_near (d : Scalar.Law Q c Δ) (w : ℂ) (hD : 0 < D) (i : Fin 3)
    (ha : 1 < a) (f : Test Q c) :
    near d w hD (carry d w hD i ha f) = reflectSource d i ha (near d w hD f) :=
  near_circle d w (mark i a) hD (radius_pos ha) f

theorem initial_near (d : Scalar.Law Q c Δ) (w : ℂ) (hD : 0 < D) (R : Spacing)
    (f : Test Q c) :
    initial d R (near d w (mul_pos hD R.property) f) = near d w hD f := by
  refine near_multiply d w _ _ _ ?_ f
  rw [one_div,mul_inv_cancel_right₀ R.property.ne']

theorem pulled (d : Scalar.Law Q c Δ) (R : Spacing)
    (h : Maps Δ f g (normalized i 1 R.val t)) :
    Maps Δ (initial d R f) (initial d R g) (cell i 1 t) := by
  have hs (z : Coord) : scale R.val (scale (1/R.val) z) = z := by
    rw [one_div,scale_cancel R.property]
  have ht (z : Coord) : scale (1/R.val) (scale R.val z) = z := by
    simpa only [one_div,inv_inv] using scale_cancel (inv_pos.mpr R.property) z
  have h₁ := (scaled d (one_div_pos.mpr R.property) f).reverse hs
  refine ((h₁.then_move h).then_move (scaled d (one_div_pos.mpr R.property) g)).replace ?_
  intro z
  simp only [normalized,Function.comp_apply,ht]

theorem fixed (h : Fixed d W w D) (hD : 0 < D) (hi : i ≠ 0) (ht : Short t) (R : Spacing)
    (hm : Maps Δ (near d w (mul_pos hD R.property) f) (near d w (mul_pos hD R.property) g)
      (normalized i 1 R.val t)) : W g = W f := by
  have h₁ := pulled d R hm
  rw [initial_near d w hD R f,initial_near d w hD R g] at h₁
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hp := pivot_pos ht.1 ht.2.1
  have he : g = carry d w hD i hp (carry d w hD i h₂ f) := by
    apply near_injective d w hD
    rw [carry_near d w hD,carry_near d w hD]
    exact h₁.unique (paired d hi ht _)
  rw [he,carry_fixed h hD,carry_fixed h hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
