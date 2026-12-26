module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Weight

/-! An entire family of finite products with its exact restriction to unitary rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

variable {f g : Wave N L} {A : ℝ} {z : ℂ}

variable {R : Action N d} {p : Option Momentum} {F : Carrier d →ₗ[ℂ] Wave N L}

def iterate (β : ℝ) (T : Turn N) (g : Wave N L) (z : ℂ) : ℕ → Wave N L
  | 0 => g
  | m+1 => motion β T (potential N L β) z (iterate β T g z m)

theorem differentiable (hβ : 0 ≤ β) (T : Turn N) (g : Wave N L) (m : ℕ) :
    Differentiable ℂ (fun z => iterate β T g z m) := by
  induction m with
  | zero => exact differentiable_const _
  | succ n ih => exact Charge.differentiable_motion hβ T _ ih

theorem Weight.iterate_le (hf : Weight β b f) (hβ : 0 ≤ β) (h : i ≠ j) (hz : ‖z‖ ≤ 1)
    (hg : Below f A g) (m : ℕ) :
    Below f ((Real.exp (2 * β * (L.val : ℝ)^2 * ‖z‖^2) * b)^m * A)
      (iterate β (turn h) g z m) := by
  induction m with
  | zero => simpa only [pow_zero, one_mul, iterate] using hg
  | succ m ih =>
    rw [pow_succ', mul_assoc, iterate]
    exact hf.step hβ h hz ih

theorem copy_step (hF : IsCopy β b R p E F) (h : i ≠ j) (u : ℝ) (v : Carrier d) :
    motion β (turn h) (potential N L β) (u * Complex.I) (F v) =
      ((b * Real.exp (-E) : ℝ) : ℂ) • F (R (Casimir.rot h u) v) := by
  rw [Charge.motion_mul_I (invariant N L β), turned_copy hF, motion_eigen _ (hF.2 _).1]

theorem copy_iterate (hF : IsCopy β b R p E F) (h : i ≠ j) (u : ℝ) (v : Carrier d) (m : ℕ) :
    iterate β (turn h) (F v) (u * Complex.I) m =
      ((b * Real.exp (-E) : ℝ) : ℂ)^m • F (R (Casimir.rot h (m * u)) v) := by
  induction m with
  | zero => simp only [iterate, pow_zero, Nat.cast_zero, zero_mul, Casimir.rot_zero, map_one,
      one_apply_eq_self, one_smul]
  | succ m ih =>
    rw [iterate, ih, map_smul, copy_step hF, smul_smul, pow_succ, Nat.cast_succ, add_mul,
      one_mul, add_comm _ u, Casimir.rot_add, map_mul, mul_apply_eq_comp]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
