module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Radius
import Mathlib.Tactic.Positivity

/-! Fix the price of the local moments before specifying the requested accuracy of the conditional test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Filter Finset Meet Real
open Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius constant positive)
open scoped Classical

variable {l : Filter ℕ} {a F : ℕ → ℝ} {N : ℕ → ℕ} {k B : ℕ} {δ D : ℝ}

theorem factor_bound (ha : PositiveScale l a) (hN : Bounded l a (fun s => (N s:ℝ)))
    (hF : Bounded l a F) (k : ℕ) :
    Bounded l a (fun s => coefficient k (N s) (F s)) := by
  have hx := field_cost ha hN hF k
  have hi := Shift.Scale.reciprocal ha hx k
  have hb := (hx.mul (constant ha zero_le_one)).mul hi
  exact ((hx.mul (tail_cost ha hN hF k)).mul (hb.add hb ha)).mul hi

theorem payment (ha : PositiveScale l a) (hB : 1 ≤ B) (hd : 0 < δ)
    (hF : Bounded l a F) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ M : ℕ, ∀ᶠ s in l,
      (1+slot k (radius a B s) (F s))^(exponent k) ≤ exp (C * window a s) ∧
        coefficient k (radius a B s) (F s) *
          exp (-(δ * cap (radius a B s) ⌈window a s^2⌉₊)) ≤ a s^M := by
  have hN := bounded_radius ha B
  obtain ⟨C,hC,h⟩ := slot_power ha hN hF k
  have ht := (factor_bound ha hN hF k).times (radius_decay ha hB hd)
  refine ⟨C+1,by positivity,fun M => ?_⟩
  filter_upwards [h,ha.large,rapid_le ha ht M] with s hs hl he
  exact ⟨hs.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hl))),he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
