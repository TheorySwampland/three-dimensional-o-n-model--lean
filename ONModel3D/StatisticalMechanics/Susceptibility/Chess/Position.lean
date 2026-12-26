module

public import ONModel3D.StatisticalMechanics.Susceptibility.Chess.Mirror

/-! A rectangle starts at the zero corner of the torus. After reflection
in a bond and translation by one width, its two copies lie side by side
in the rectangle with doubled width. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess

open PhaseDiagram StatMech.FrontierA

variable {k : ℕ} {x : DyadicTorus k} {w : Fin 3 → ℕ} {d : Fin 3}

def Within (w : Fin 3 → ℕ) (x : DyadicTorus k) : Prop :=
  ∀ i, (x i).val < w i

def twice (w : Fin 3 → ℕ) (d : Fin 3) : Fin 3 → ℕ :=
  fun i => if i = d then 2 * w i else w i

def offset (k : ℕ) (w : Fin 3 → ℕ) (d : Fin 3) : DyadicTorus k :=
  Pi.single d (w d : ZMod (2^(k+2)))

theorem lower (hw : w d ≤ 2^(k+1)) (hx : Within w x) : isingTorusInLowerHalf d x :=
  (hx d).trans_le hw

theorem offset_val (hw : w d ≤ 2^(k+1)) : (offset k w d d).val = w d := by
  rw [offset, Pi.single_eq_same, ZMod.val_natCast_of_lt]
  have h : 0 < 2^(k+1) := by positivity
  rw [pow_succ' 2 (k+1)]
  omega

theorem within_shift (hw : w d ≤ 2^(k+1)) (hx : Within w x) :
    Within (twice w d) (offset k w d + x) := by
  intro i
  rw [Pi.add_apply]
  by_cases hi : i = d
  · subst i
    have h₁ := hx d
    have h₂ : 2^(k+2) = 2*2^(k+1) := pow_succ' 2 (k+1)
    rw [ZMod.val_add_of_lt (by rw [offset_val hw]; omega), offset_val hw, twice,
      ite_eq_left rfl]
    omega
  simpa only [offset, Pi.single_eq_of_ne hi, zero_add, twice, ite_eq_right hi] using hx i

theorem within_mirror (hw : w d ≤ 2^(k+1)) (hx : Within w x) :
    Within (twice w d) (offset k w d + isingTorusReflectSite d x) := by
  intro i
  rw [Pi.add_apply]
  by_cases hi : i = d
  · subst i
    have h₁ := hx d
    have h₂ : 2^(k+2) = 2*2^(k+1) := pow_succ' 2 (k+1)
    rw [isingTorusReflectSite_apply_same,
      ZMod.val_add_of_le (by rw [offset_val hw, isingTorusReflectCoord_val]; omega),
      offset_val hw, isingTorusReflectCoord_val, twice, ite_eq_left rfl]
    omega
  simpa only [offset, Pi.single_eq_of_ne hi, zero_add, twice, ite_eq_right hi,
    isingTorusReflectSite_apply_of_ne d i hi] using hx i

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess
