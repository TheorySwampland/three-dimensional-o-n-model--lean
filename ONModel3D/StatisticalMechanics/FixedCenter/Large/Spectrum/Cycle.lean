module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Axis
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Hankel
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Real characters of a finite cycle and the comparison of the cosine
transforms of reflection positive sequences, infrared/decay.md, lines
117–135. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

section Character

variable {L : ℕ} [NeZero L]

/-- The character of the cycle at the frequency `k`. -/
def wind (k x : ZMod L) : ℂ := ZMod.stdAddChar (k * x)

def cosine (k x : ZMod L) : ℝ := (wind k x).re

def sine (k x : ZMod L) : ℝ := (wind k x).im

theorem wind_add (k x y : ZMod L) : wind k (x+y) = wind k x * wind k y := by
  rw [wind,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem wind_comm (k x : ZMod L) : wind k x = wind x k :=
  congrArg (ZMod.stdAddChar (N := L)) (mul_comm k x)

theorem wind_zero (x : ZMod L) : wind 0 x = 1 := by
  rw [wind,zero_mul,AddChar.map_zero_eq_one]

theorem wind_cast (k x : ZMod L) :
    wind k x = Complex.exp (2 * Real.pi * Complex.I * (k.val * x.val : ℕ) / L) := by
  have h : k * x = ((k.val * x.val : ℕ) : ZMod L) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [wind,h]
  have h' := ZMod.stdAddChar_coe (N := L) ((k.val * x.val : ℕ) : ℤ)
  rwa [Int.cast_natCast,Int.cast_natCast] at h'

theorem wind_neg (k x : ZMod L) : wind k (-x) = (starRingEnd ℂ) (wind k x) := by
  rw [wind,wind,mul_neg,AddChar.map_neg_eq_conj]

theorem cosine_neg (k x : ZMod L) : cosine k (-x) = cosine k x := by
  rw [cosine,wind_neg,Complex.conj_re]
  rfl

theorem sine_neg (k x : ZMod L) : sine k (-x) = -sine k x := by
  rw [sine,wind_neg,Complex.conj_im]
  rfl

theorem cosine_sub (k x y : ZMod L) :
    cosine k (x-y) = cosine k x * cosine k y + sine k x * sine k y := by
  rw [sub_eq_add_neg,cosine,wind_add,Complex.mul_re,wind_neg,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add]
  rfl

theorem cosine_zero (x : ZMod L) : cosine 0 x = 1 := by rw [cosine,wind_zero,Complex.one_re]

theorem sine_zero (x : ZMod L) : sine 0 x = 0 := by rw [sine,wind_zero,Complex.one_im]

theorem cosine_eq (k x : ZMod L) :
    cosine k x = Real.cos (2 * Real.pi * k.val / L * x.val) := by
  have h : 2 * Real.pi * Complex.I * (k.val * x.val : ℕ) / L =
      ((2 * Real.pi * k.val / L * x.val : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [cosine,wind_cast,h,Complex.exp_ofReal_mul_I_re]

theorem sum_cast (F : ZMod L → ℝ) : ∑ x, F x = ∑ x ∈ Finset.range L, F (x : ZMod L) := by
  refine (Finset.sum_nbij' (fun x : ℕ => (x : ZMod L)) ZMod.val ?_ ?_ ?_ ?_ ?_).symm
  · exact fun _ _ => Finset.mem_univ _
  · exact fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)
  · exact fun x hx => ZMod.val_cast_of_lt (Finset.mem_range.mp hx)
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun _ _ => rfl

end Character

variable {m : ℕ} {F : ZMod (len m) → ℝ}

/-- The distance of a frequency from zero, in units of the smallest frequency. -/
def height (k : ZMod (len m)) : ℕ := min k.val (len m - k.val)

theorem height_le (k : ZMod (len m)) : height k ≤ m+1 := by
  have h := val_lt k
  unfold height len
  omega

theorem cosine_height (k x : ZMod (len m)) :
    cosine k x = Real.cos (freq m (height k) * x.val) := by
  have hk := (ZMod.val_lt k).le
  rcases le_total k.val (len m - k.val) with h | h
  · rw [height,min_eq_left h,cosine_eq]
    rfl
  · have he : freq m (len m - k.val) * x.val =
        (x.val : ℕ) * (2 * Real.pi) - 2 * Real.pi * k.val / len m * x.val := by
      have hl := len_ne m
      rw [freq,Nat.cast_sub hk]
      field_simp
    rw [height,min_eq_right h,cosine_eq,he,Real.cos_nat_mul_two_pi_sub]

theorem sum_cosine (F : ZMod (len m) → ℝ) (k : ZMod (len m)) :
    ∑ x, F x * cosine k x = cosineSum m (fun x => F x) (height k) := by
  rw [sum_cast,cosineSum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [cosine_height,ZMod.val_cast_of_lt (Finset.mem_range.mp hx)]

theorem even_cast (he : ∀ x, F (-x) = F x) (x : ℕ) (hx : x ≤ len m) :
    F ((len m - x : ℕ) : ZMod (len m)) = F x := by
  rw [Nat.cast_sub hx,ZMod.natCast_self,zero_sub,he]

theorem transform_le (h : Hankel m (fun x => F x)) (he : ∀ x, F (-x) = F x)
    {l k : ZMod (len m)} (hl : height l ≤ height k) (hk : height k ≤ m) :
    ∑ x, F x * cosine k x ≤ ∑ x, F x * cosine l x := by
  rw [sum_cosine,sum_cosine]
  exact h.cosine_le (even_cast he) hl hk

theorem transform_le_zero (h : Hankel m (fun x => F x)) (he : ∀ x, F (-x) = F x)
    (k : ZMod (len m)) : ∑ x, F x * cosine k x ≤ ∑ x, F x * cosine 0 x := by
  have h0 : height (0 : ZMod (len m)) = 0 := by rw [height,ZMod.val_zero,Nat.zero_min]
  rw [sum_cosine,sum_cosine,h0]
  exact h.cosine_le_zero (even_cast he) (height_le k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
