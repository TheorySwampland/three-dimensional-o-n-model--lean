module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Table
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Harmonic
import Mathlib.Tactic

/-! Cosine inversion of the even time-correlation function on a finite
prism. Frequencies are indexed by the full cyclic group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open FixedCenter.Large.Spectrum (cosine sine wind angle wind_phase phase)
open FixedCenter.Large
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

theorem cos_time (h : ZMod n) (j : ℕ) :
    cosine h j = Real.cos (j * angle h) := by
  have he := wind_phase h j
  rw [Int.cast_natCast,Int.cast_natCast] at he
  rw [cosine,he,phase,Complex.exp_ofReal_mul_I_re]

theorem cos_origin (h : ZMod n) : cosine h 0 = 1 := by
  rw [cosine,Spectrum.wind_comm,Spectrum.wind_zero,Complex.one_re]

def amplitude (f : ZMod n → ℝ) (h : ZMod n) : ℝ :=
  (∑ t, f t * cosine h t) / n

theorem coefficient_real {f : ZMod n → ℝ} (he : ∀ t, f (-t) = f t) (h : ZMod n) :
    Spectrum.coefficient (fun t => (f t : ℂ)) h = (amplitude f h : ℂ) := by
  rw [Spectrum.coefficient,amplitude,Complex.ofReal_div,Complex.ofReal_natCast,
    ← Spectrum.sum_even he]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun t => (f t:ℂ) * conj (wind h t))]
  simp only [Equiv.neg_apply,he,Spectrum.wind_neg,starRingEnd_self_apply]

theorem invert {f : ZMod n → ℝ} (he : ∀ t, f (-t) = f t) (t : ZMod n) :
    f t = ∑ h, amplitude f h * cosine h t := by
  have h := congrArg Complex.re (Spectrum.fourier_inversion (fun u => (f u:ℂ)) t)
  simpa only [coefficient_real he,Complex.re_sum,Complex.ofReal_re,Complex.re_ofReal_mul,
    cosine] using h

variable {N L : ℕ+}

def mode (L : ℕ+) (β : ℝ) (i : Fin N) (x y : ZMod L.val) (h : ZMod n) : ℝ :=
  amplitude (fun t : ZMod n => site (L := L) β i (t,x,y)) h

theorem invert_site (β : ℝ) (i : Fin N) (t : ZMod n) (x y : ZMod L.val) :
    site (L := L) β i (t,x,y) = ∑ h : ZMod n, mode L β i x y h * cosine h t :=
  invert (f := fun u => site (L := L) β i (u,x,y)) (fun _ => site_time _ _ _ _ _) t

theorem sum_mode (β : ℝ) (i : Fin N) (x y : ZMod L.val) :
    ∑ h : ZMod n, mode L β i x y h = site (L := L) β i ((0:ZMod n),x,y) := by
  simpa only [cos_origin,mul_one] using (invert_site β i (0:ZMod n) x y).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
