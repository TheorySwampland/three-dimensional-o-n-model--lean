module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Rect.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Uniform loss on a rectangular collar for all rows with lattice
scale times thermal mass at most one. The exterior may be stopped
at any finite cutoff containing the enlarged rectangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block

open MeasureTheory Filter Guard
open Recovery.Block (Size inflate erode)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem increment_free (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ β : Length.Band, (n:ℝ)*Thermal.m β ≤ 1 →
      ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → m*k ≤ n →
      ∀ e : Site × Site, Size e n M → ∀ B : Finset Site,
      (Disjoint B (rect (inflate e (12*n))) →
        information β ∅ B (rect (inflate e k)) ≤ information β ∅ B (rect e) + C/m) ∧
      (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
        information β ∅ B (Ω \ rect e) ≤ information β ∅ B (Ω \ rect (inflate e k)) + C/m) := by
  obtain ⟨A,hA,h⟩ := Sheet.Rect.bound Current.bounded_twist 9
  refine ⟨6 * (((M:ℝ)+2)^3*A), by positivity, ?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hv hn β hb m k hm _ hp e hs B
  have hu := Strip.all_faces hA (hv β hb) hn hm hp hs B Finset.univ
  have he : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by decide
  simpa only [Recovery.Block.Strip.stage_full,he,Nat.cast_ofNat,mul_div_assoc] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block
