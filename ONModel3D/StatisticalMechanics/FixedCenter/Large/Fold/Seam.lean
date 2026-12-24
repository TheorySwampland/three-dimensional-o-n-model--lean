module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Folded
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The untwisted partition functions of the prism and of the skew quotient
differ only by the bonds across one diagonal layer,
uniform-phase-diagram/center/frequency.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {n h : ℕ} [NeZero n] [NeZero h] [NeZero (2 * h)]

/-- The unfolded diagonal layers of the skew quotient. -/
def straight (n h : ℕ) (x : Fin (2 * h) × (ZMod n × ZMod (2 * h))) :
    ZMod h × ZMod (2 * n) × ZMod (2 * h) :=
  skewMap n h (2 * h) ![x.2.1.val, x.1 - x.2.1.val, x.2.2.val]

omit [NeZero h] in
theorem straight_injective (hn : 2 * h ∣ n) : Function.Injective (straight n h) := by
  rintro ⟨k, y, z⟩ ⟨k', y', z'⟩ he
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := skewMap_eq_zero
    (x := ![(y.val : ℤ), (k : ℕ) - (y.val : ℤ), z.val] -
      ![(y'.val : ℤ), (k' : ℕ) - (y'.val : ℤ), z'.val])
    ((AddMonoidHom.map_sub (skewMap n h (2 * h)) _ _).trans (sub_eq_zero.mpr he))
  obtain ⟨a, ha⟩ := hn
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu hv hw
  have ha' : (n : ℤ) = 2 * h * a := by exact_mod_cast ha
  push_cast at hu hv hw
  have hk : (k : ℕ) = k' := by
    have hd : ((2 * h : ℕ) : ℤ) ∣ (k : ℤ) - k' := ⟨u - 2 * a * v, by
      push_cast
      linear_combination 2 * hu - hv - 2 * v * ha'⟩
    have h1 := k.2
    have h2 := k'.2
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  obtain rfl : k = k' := Fin.ext hk
  have hy : y = y' := by
    have hd : (n : ℤ) ∣ (y.val : ℤ) - y'.val := ⟨v, by linarith only [hv]⟩
    have h1 := ZMod.val_lt y
    have h2 := ZMod.val_lt y'
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    exact ZMod.val_injective n (by omega)
  have hz : z = z' := by
    have hd : ((2 * h : ℕ) : ℤ) ∣ (z.val : ℤ) - z'.val := ⟨w, by push_cast; exact hw⟩
    have h1 := ZMod.val_lt z
    have h2 := ZMod.val_lt z'
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    exact ZMod.val_injective _ (by omega)
  rw [hy, hz]

/-- The chart by unfolded diagonal layers. -/
def straightChart (hn : 2 * h ∣ n) :
    Fin (2 * h) × (ZMod n × ZMod (2 * h)) ≃ ZMod h × ZMod (2 * n) × ZMod (2 * h) :=
  Equiv.ofBijective (straight n h) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨straight_injective hn, by
      simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring⟩)

omit [NeZero n] [NeZero h] in
theorem val_succ_of_lt {k : Fin (2 * h)} (hk : (k : ℕ) + 1 < 2 * h) :
    ((k + 1 : Fin (2 * h)) : ℕ) = k + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * h), Nat.mod_eq_of_lt hk]

theorem straightChart_zero (hn : 2 * h ∣ n) {k : Fin (2 * h)} (hk : (k : ℕ) + 1 < 2 * h)
    (b : ZMod n × ZMod (2 * h)) :
    straightChart hn (k, b) + skewMap n h (2 * h) (Pi.single 0 1) =
      straightChart hn (k + 1, (b.1 + 1, b.2)) := by
  obtain ⟨u, hu⟩ := val_add_one b.1
  obtain ⟨a, ha⟩ := (Int.natCast_dvd_natCast.mpr ((Dvd.intro_left 2 rfl).trans hn) : (h : ℤ) ∣ n)
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), hu, val_succ_of_lt hk]
    push_cast
  · exact ⟨-(a * u), by linear_combination -u * ha⟩
  · exact ⟨-u, by ring⟩
  · exact ⟨0, by ring⟩

theorem straightChart_one (hn : 2 * h ∣ n) {k : Fin (2 * h)} (hk : (k : ℕ) + 1 < 2 * h)
    (b : ZMod n × ZMod (2 * h)) :
    straightChart hn (k, b) + skewMap n h (2 * h) (Pi.single 1 1) = straightChart hn (k + 1, b) := by
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide), val_succ_of_lt hk]
    push_cast
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩

theorem straightChart_two (hn : 2 * h ∣ n) (k : Fin (2 * h)) (b : ZMod n × ZMod (2 * h)) :
    straightChart hn (k, b) + skewMap n h (2 * h) (Pi.single 2 1) =
      straightChart hn (k, (b.1, b.2 + 1)) := by
  obtain ⟨u, hu⟩ := val_add_one b.2
  refine (AddMonoidHom.map_add _ _ _).symm.trans (skewMap_eq ?_ ?_ ?_)
  all_goals
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide), hu]
    push_cast
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨-u, by ring⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
