module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The unperturbed spherical radius separates the slope readings.
The two errors are allowed arbitrary radial dependence with small Lipschitz norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Real Biarc
open Bow.Fan (Chart Steady Wide radialSize)
open Latitude (widths)
open Portal (pitch Tight above)
open Pencil (Band depth)
open scoped RealInnerProductSpace

variable {a u v r s j θ : ℝ}
    {g : Chart} {ε : ℝ} {t m : ℝ → ℝ}

theorem smooth {C : ℝ} (ht : Steady C t) : ContinuousOn t widths := by
  have h : LipschitzOnWith ⟨|C|,abs_nonneg C⟩ t widths := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun r hr s hs => ?_
    rw [Real.dist_eq r s]
    exact (ht r hr s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  exact h.continuousOn

theorem pitch_continuous (ha : Pencil.Small a) (hw : Wide θ g)
    (hr : ∀ r ∈ widths, Band (radialSize θ g r)) :
    ContinuousOn (fun r => pitch a (radialSize θ g r)) widths := by
  have hc := smooth hw.upper
  have h₁ := continuous_cos.comp_continuousOn hc
  have h₂ := continuous_sin.comp_continuousOn hc
  exact h₁.div (continuous_sqrt.comp_continuousOn ((h₂.pow 2).sub continuousOn_const))
    fun r h => (lt_of_lt_of_le (by norm_num) (ha.depth_bounds (hr r h)).1).ne'

theorem continuous (ha : Pencil.Small a) (hw : Wide θ g)
    (hr : ∀ r ∈ widths, Band (radialSize θ g r))
    (ht : Tight (ε*a) (fun r => t r-pitch a (radialSize θ g r))) (hm : Tight (ε*a) m) :
    ContinuousOn (fun r => curvature (Pencil.level a) j (t r) (m r)) widths := by
  have hc : ContinuousOn t widths :=
    ((smooth ht.2).add (pitch_continuous ha hw hr)).congr fun _ _ => (sub_add_cancel ..).symm
  have hd := smooth hm.2
  have hh : ContinuousOn (fun r => side (Pencil.level a) j (t r) (m r)) widths :=
    (hc.mul continuousOn_const).add (hd.mul continuousOn_const)
  exact ((hc.mul continuousOn_const).sub (hd.mul continuousOn_const)).neg.div
    (continuous_sqrt.comp_continuousOn (continuousOn_const.add (hh.pow 2)))
    fun _ _ => (size_positive _).ne'

theorem speed (ha : Pencil.Small a) (hj : |j| = a) (he : ε*a ≤ 1/10^8)
    (hw : Wide θ g) (hr : ∀ r ∈ widths, Band (radialSize θ g r))
    (ht : Tight (ε*a) (fun r => t r-pitch a (radialSize θ g r))) (hm : Tight (ε*a) m)
    (ht' : ∀ r ∈ widths, |t r| ≤ 4) (hm' : ∀ r ∈ widths, |m r| ≤ 1)
    (h₁ : r ∈ widths) (h₂ : s ∈ widths) (hs : r < s) :
    |r-s| ≤ 10^8 * |curvature (Pencil.level a) j (t r) (m r) -
      curvature (Pencil.level a) j (t s) (m s)| := by
  have hx := hw.lower r h₁ s h₂ hs
  have hy := sharp ⟨ha.1,by linarith only [ha.2]⟩ (hr r h₁) (hr s h₂)
    (by linarith only [hs,hx])
  have hz := recover ha.level_bounds (by rw [hj]; linarith only [ha.2] : |j| ≤ 1/100)
    (ht' r h₁) (hm' r h₁) (ht' s h₂) (hm' s h₂)
  have h₃ := ht.2 r h₁ s h₂
  have h₄ := hm.2 r h₁ s h₂
  rw [Real.dist_eq] at h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_right he (abs_nonneg (r-s))
  have h₆ := abs_of_neg (sub_neg.mpr hs)
  linarith only [hx,hy,hz,(abs_le.mp h₃).1,h₄,h₅,h₆,hs,le_abs_self (t r-t s)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
