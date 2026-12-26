module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Mode
import Mathlib.Tactic

/-! At each frequency the quadratic form of a temporal table is
its squared Fourier amplitude times the spin coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open FixedCenter.Large.Spectrum (cosine sine wind cosine_sub)
open Finset

variable {N L : ℕ+} {n : ℕ} [NeZero n] {I : Type} [Fintype I]

def signal (w : I → ℝ) (t : I → ZMod n) (h : ZMod n) : ℂ :=
  ∑ j, (w j : ℂ) * wind h (t j)

theorem signal_sq (w : I → ℝ) (t : I → ZMod n) (h : ZMod n) :
    ‖signal w t h‖^2 =
      ∑ j, ∑ k, w j * w k * cosine h (t k - t j) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [signal,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    sum_mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [cosine_sub,cosine,cosine,sine,sine]
  ring

theorem cross_signal (β : ℝ) (i : Fin N) (w : I → ℝ) (t : I → ZMod n) (x : ZMod L.val) :
    cross β (table (L := L) i w t 0) (table i w t 0) x =
      ∑ h, mode L β i x 0 h * ‖signal w t h‖^2 := by
  rw [cross_table]
  simp only [sub_self,signal_sq,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [invert_site,mul_sum]
  exact sum_congr rfl fun h _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
