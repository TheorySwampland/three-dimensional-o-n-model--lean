module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Blend the two comparisons with the exact mask values.
They are used only on the supports of their respective factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

theorem interpolate {a b c m R : ℝ} (hm : m ∈ Icc (0:ℝ) 1)
    (ha : m ≠ 0 → |c-a| ≤ R) (hb : m ≠ 1 → |c-b| ≤ R) :
    |c-(b+m*(a-b))| ≤ R := by
  by_cases h₀ : m = 0
  · subst m
    simpa only [zero_mul,add_zero] using hb zero_ne_one
  by_cases h₁ : m = 1
  · subst m
    rw [one_mul,show b+(a-b) = a by ring]
    exact ha h₀
  rw [show c-(b+m*(a-b)) = m*(c-a)+(1-m)*(c-b) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hm.1,abs_of_nonneg (sub_nonneg.mpr hm.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha h₀) hm.1)
    (mul_le_mul_of_nonneg_left (hb h₁) (sub_nonneg.mpr hm.2))).trans_eq (by ring)

theorem Comparison.agreement (p : Comparison F w t s n v τ δ ε h B G H K)
    (hy : y ≠ 0) (hc : ‖y+c‖ ≤ h) :
    |observed F w t s c y - reference F w n t s y| ≤
      price w.u n τ δ h B G H K * weight τ δ y := by
  refine interpolate (Diagonal.range n t s y) (fun hm => ?_) (p.one_side hy hc)
  exact (p.translated hy (p.range.compact hm) hc).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right p.center_price).trans (le_add_of_nonneg_right p.far_price))
    (Diagonal.positive τ δ y).le)

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
