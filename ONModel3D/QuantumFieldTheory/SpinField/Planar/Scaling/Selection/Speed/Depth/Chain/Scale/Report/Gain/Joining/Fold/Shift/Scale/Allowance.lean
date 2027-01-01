module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Amount
import Mathlib.Tactic.NormNum

/-! Fix the common sheet bound before selecting the comparison precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale

open Filter Real Meet
variable {l : Filter ℕ} {a F G : ℕ → ℝ} {c d D B : ℝ} {k N m M : ℕ}

def panel (a : ℕ → ℝ) (M s : ℕ) := 4*radius a M s
def factor (a : ℕ → ℝ) (D : ℝ) (s : ℕ) := exp (D*window a s)

theorem panel_bound (ha : PositiveScale l a) (M : ℕ) :
    Bounded l a (fun s => (panel a M s:ℝ)) := by
  simpa only [panel,Nat.cast_mul,Nat.cast_ofNat] using
    (constant ha (by norm_num : (0:ℝ) ≤ 4)).mul (bounded_radius ha M)

theorem grants (ha : PositiveScale l a) (hD : 0 ≤ D) (k M : ℕ) :
    ∃ H ≥ (0:ℝ), ∀ᶠ s in l, Energy.ceiling k (panel a M s) (factor a D s) ≤ exp (H*window a s) ∧
      Energy.premium k (panel a M s) (factor a D s) ≤ exp (H*window a s) := by
  have ht := cost ha (base ha (panel_bound ha M) (positive l a hD) k) k
  exact simultaneous ha ht (reciprocal ha ht k)

theorem allowance (ha : PositiveScale l a) (hm : 1 ≤ m)
    (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 < d) (hD : 0 ≤ D) (k M N : ℕ) :
    ∃ P : ℕ, ∀ᶠ s in l, amount k (radius a m s) (panel a M s) d (factor a D s)
      c B (factor a D s) (a s^P) ≤ a s^N := by
  have hg := panel_bound ha M
  have hf := positive l a hD
  exact consume ha ((constant ha zero_le_one).add (tariff ha hg hf k) ha)
    (hf.times (delay ha hB hc hd hm hg hf k)) N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale
end
