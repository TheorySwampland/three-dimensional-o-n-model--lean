module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
import Mathlib.Tactic.FinCases

/-! Coordinate comparison in the positive orthant, followed by the
determinant estimate at an arbitrary common negative background. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop

open NonGaussian StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {F : Site → ℝ} {u v w x : Site} {r : ℕ}

/-- Increasing the three coordinates successively uses only the axis
mirrors. This applies to either harmonic kernel. -/
theorem orthant (hF : Charge.HasMirrorOrder F) (hu : 0 ≤ u) (huv : u ≤ v) :
    F v ≤ F u := by
  have step (y : Site) (i : Fin 3) (hy : y i = u i) :
      F (Function.update y i (v i)) ≤ F y := by
    have h₀ : 0 ≤ u i := hu i
    have h₁ : u i ≤ v i := huv i
    have h := hF.axis y i (v i + y i) (.inl ⟨add_nonneg (h₀.trans h₁) (h₀.trans hy.ge),
      by rw [two_mul, hy]; exact add_le_add h₁ le_rfl⟩)
    simpa only [axisReflection, add_sub_cancel_right] using h
  let a := Function.update u 0 (v 0)
  let b := Function.update a 1 (v 1)
  have he : Function.update b 2 (v 2) = v := by
    funext i
    fin_cases i <;> simp [a, b]
  rw [← he]
  exact (step b 2 (by simp [a, b])).trans
    ((step a 1 (by simp [a])).trans (step u 0 rfl))

/-- The crossed term of the determinant costs at most the magnetic
value at the outer point. The inner point need only dominate a single
axial step and lie coordinatewise below the outer point. -/
theorem background (β : Band) (hx : x ≤ 0) (hw : 0 ≤ w) (hwv : w ≤ v)
    (hr : (r : ℤ) ≤ w 0) :
    twoPoint (XY.freeState β) (v - Pi.single 0 (r : ℤ)) - twoPoint (XY.freeState β) v ≤
      Bridge.background (XY.freeState β) x w v := by
  have hβ := (in_band β.property).1
  have h := Return.Active.band β
  have hrw : (Pi.single 0 (r : ℤ) : Site) ≤ w := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa only [Pi.single_eq_same] using hr
    · rw [Pi.single_eq_of_ne hi]
      exact hw i
  have hm := orthant h.magnetic_order (sub_nonneg.mpr hwv) (sub_le_sub_left hrw v)
  have hk : twoPoint (XY.freeState β) (x-w) ≤ twoPoint (XY.freeState β) x := by
    rw [← h.twoPoint_neg (x-w), ← h.twoPoint_neg x]
    exact orthant h.magnetic_order (neg_nonneg.mpr hx) (neg_le_neg (sub_le_self _ hw))
  refine le_trans ?_ (Bridge.background_determinant hβ x w v)
  refine sub_le_sub hm ?_
  exact (div_le_iff₀ (Bridge.Arm.spinTwoPoint_pos hβ x)).mpr
    (mul_le_mul_of_nonneg_left hk (h.twoPoint_nonneg v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop
