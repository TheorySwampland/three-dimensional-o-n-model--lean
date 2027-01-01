module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Room
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The span shared by the correction, the centered ticket and both posterior estimates covers every fixed multiple of the logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Filter Asymptotics Real
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {R S j : ℕ → ℕ} {B M P : ℕ} {c : ℝ}

def span (R j : ℕ → ℕ) (a : ℕ → ℝ) (M s : ℕ) :=
  min (R (j s)) (panel a M s/2)

theorem long (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ)) (hM : 1 ≤ M) (Z : ℝ) :
    ∀ᶠ s in l, Z * window a s ≤ span R j a M s := by
  have ht := hr.bound (by positivity : 0 < (|Z|+1)⁻¹)
  filter_upwards [ha.large,ht,Shift.Scale.rapid_radius ha hM one_pos |Z| (abs_nonneg Z)]
    with s hs hu he
  have hp := zero_le_one.trans hs
  rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hu
  have hy := (le_inv_mul_iff₀ (by positivity : 0 < |Z|+1)).mp hu
  have hx := mul_le_mul_of_nonneg_right (le_abs_self Z) hp
  have hh := neg_le_neg_iff.mp (exp_le_exp.mp he.2)
  rw [one_mul] at hh
  rw [span,Nat.cast_min]
  refine le_min ((mul_le_mul_of_nonneg_right
    ((le_abs_self Z).trans (le_add_of_nonneg_right zero_le_one)) hp).trans hy) ?_
  exact hx.trans (hh.trans (Nat.cast_le.mpr (by unfold panel; omega)))

theorem enough (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ)) (hM : 1 ≤ M) (Z : ℝ) :
    ∀ᶠ s in l, Z ≤ span R j a M s := by
  filter_upwards [ha.large,long ha hr hM |Z|] with s hs ht
  exact (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) hs).trans ht)

theorem decays (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ)) (hM : 1 ≤ M)
    {f : ℕ → ℕ} (hf : ∀ s, span R j a M s ≤ f s) (hc : 0 < c) :
    Rapid l a (fun s => exp (-(c*f s))) := by
  intro d _
  filter_upwards [long ha hr hM (d/c)] with s he
  refine ⟨(exp_pos _).le,exp_le_exp.mpr (neg_le_neg ?_)⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at he
  rw [mul_comm c]
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf s)) hc.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
