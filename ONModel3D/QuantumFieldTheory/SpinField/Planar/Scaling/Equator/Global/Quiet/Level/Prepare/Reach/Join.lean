module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Orbit
import UniqueCFT.Analysis.Modular.Limit.Truncate
import Mathlib.Tactic.Linarith

/-! Successive imaginary modular times can be added up to a half period.
With a low spectral cutoff, both strips are restrictions of the same
entire function. Closure removes the cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Reach

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (smooth smooth_differentiable smooth_real smooth_bound)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y z : H} {a b : ℝ}

private theorem smooth_bounded (S : StandardSubspace H) (n : ℕ) (x : H) (ha : a ≤ Real.pi) :
    ∃ C, ∀ w : ℂ, 0 ≤ w.im → w.im ≤ a → ‖smooth S n w x‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := smooth_bound S n
  exact ⟨C * ‖x‖,fun w h₀ h₁ => (smooth S n w).le_of_opNorm_le (hC w ⟨h₀,h₁.trans ha⟩) x⟩

private theorem smooth_shift (h : Reach (fun t => unitary S t) x y a)
    (ha : 0 < a) (ha' : a ≤ Real.pi) (n : ℕ) (w : ℂ) :
    smooth S n (w + a * I) x = smooth S n w y := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  have hs : Differentiable ℂ (fun z => smooth S n z x) :=
    (smooth_differentiable S n).clm_apply (differentiable_const x)
  have hs' : Differentiable ℂ (fun z => smooth S n z y) :=
    (smooth_differentiable S n).clm_apply (differentiable_const y)
  have he : (fun z : ℂ => smooth S n (z + a * I) x) = fun z => smooth S n z y := by
    refine Perturb.entire_ext (hs.comp (differentiable_id.add_const _)) hs' fun t => ?_
    have ht := strip_agree ha hs.differentiableOn hs.continuous.continuousOn
      (smooth_bounded S n x ha')
      ((low S n).differentiable.comp_differentiableOn hd)
      ((low S n).continuous.comp_continuousOn hc)
      ⟨‖low S n‖ * C,fun z hz hz' => ((low S n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC z hz hz') (norm_nonneg _))⟩
      (fun r => ?_) (z := t + a * I) (by simp [ha.le]) (by simp)
    · rw [ht,Function.comp_apply,h₁,smooth_real]
      exact motion_low_apply S n t y
    · rw [Function.comp_apply,h₀,smooth_real]
      exact (motion_low_apply S n r x).symm
  exact congrFun he w

/-- Join two strips with a common intermediate vector. -/
theorem join (h : Reach (fun t => unitary S t) x y a) (h' : Reach (fun t => unitary S t) y z b)
    (ha : 0 < a) (hb : 0 < b) (hc : a + b ≤ Real.pi) :
    Reach (fun t => unitary S t) x z (a+b) := by
  refine closed (U := fun t => (unitary S t).toLinearIsometry) (add_pos ha hb)
    (low_tendsto S x) (low_tendsto S z) fun n => ?_
  have hd : Differentiable ℂ (fun w => smooth S n w x) :=
    (smooth_differentiable S n).clm_apply (differentiable_const x)
  refine ⟨_,hd.differentiableOn,hd.continuous.continuousOn,smooth_bounded S n x hc,
    fun t => smooth_real S n t x,fun t => ?_⟩
  rw [ofReal_add,add_mul,add_comm ((a:ℂ) * I),← add_assoc,
    smooth_shift h ha (by linarith only [hc,hb]),smooth_shift h' hb (by linarith only [hc,ha])]
  exact smooth_real S n t z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Reach
