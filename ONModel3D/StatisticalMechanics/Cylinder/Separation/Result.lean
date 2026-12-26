module

public import ONModel3D.StatisticalMechanics.Cylinder.Separation.Mass
import Mathlib.Tactic

/-! Exponential separation for the whole stabilizer integral,
uniform in the internal type, the rotation and the translation.
The cutoff is empty at zero separation. The input at zero already
bounds the norm of the uncut kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation

open MeasureTheory Filter Direction
open Cylinder.Frame
open Restriction (H)
open Vacuum (turn orthogonal)
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} {β m A b t : ℝ} {r : ℕ}

theorem cost_identity (hA : 0 < A) (b l a D : ℝ) :
    2 * Real.sqrt A * Real.sqrt (A * Real.exp (-b*l*(a*D)^2)) =
      (2*A) * Real.exp (-(b*a^2/2)*l*D^2) := by
  have he : Real.exp (-b*l*(a*D)^2) = Real.exp (-(b*a^2/2)*l*D^2)^2 := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_mul hA.le, Real.sqrt_sq (Real.exp_pos _).le,
    ← mul_assoc, mul_assoc 2, Real.mul_self_sqrt hA.le]

theorem pointwise (hA : 0 < A) (hm : 0 < m)
    (ht : ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      (∫ z in bad N L m t, Affinity.U N L β r z ^ 2 ∂Facing.independent N L β) ≤
        A * Real.exp (-b * L.val * t^2))
    {R : Action N d} (hR : IsType R) (g : GroupO N) (y : Square L) :
    ‖Unitary.test (Facing.law N L β) β R g y
      (Unitary.lift (Facing.law N L β) β (Affinity.U N L β r))
      (Unitary.lift (Facing.law N L β) β (Affinity.U N L β r))‖ ≤
        (2*A) * Real.exp (-(b*(scale m)^2/2) * L.val * dist (column g) (north N) ^ 2) := by
  have h₀ := ht 0 le_rfl (by norm_num)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one] at h₀
  have hu := lift_le h₀
  have hc := mass_le hm g L β r
  have ht' := ht (scale m * dist (column g) (north N))
    (mul_nonneg (scale_pos hm).le dist_nonneg) (scaled_le dist_nonneg (distance_le _ _))
  refine (Unitary.truncate (Facing.law N L β) β hR g y (Affinity.U N L β r)
    (measurable_cap _ _ m _) (disjoint hm g y)).trans ?_
  rw [← cost_identity hA]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
    (Real.sqrt_le_sqrt (hc.trans ht')) (Real.sqrt_nonneg _) (by positivity)

theorem bound (h : Tail N β r) : Decay N β r := by
  obtain ⟨A,hA,b,hb,m,hm,h⟩ := h
  have := scale_pos hm
  refine ⟨2*A,by positivity,b*(scale m)^2/2,by positivity,?_⟩
  exact h.mono fun _ ht _ _ hR g y => pointwise hA hm ht hR g y

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation
end
