module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight.Sheet

/-! After the first connection, either one old positive occurrence is
removed or the other sheet gains one active negative leg. Only the
surviving positive count enters the factorial in both cases. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge
open Collision.Group (total)

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {v : I → ℝ} {hv : 0 ≤ v} {R : Units I} {d : ℕ} {L r A B : ℝ}
    {p n s t x y : I → ℕ} {i j : I}

private theorem counted_bound (hd : total p + total t ≤ d)
    (hc : ∀ u z, sheets p t u ≠ 0 → sheets n s z ≠ 0 →
      response (double g v hv) 1 u z ≤ R.a u.2 * R.b z.2) :
    counted g v p n s t ≤ mass g v * (d.factorial : ℝ) * R.value p n s t := by
  have h := Weight.counted_le g v hv (fun u => R.a u.2) (fun z => R.b z.2)
    (fun u => R.ha u.2) (fun z => R.hb z.2) p n s t hc
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.factorial_le hd)) (mass_pos g v).le) (R.value_nonneg p n s t))

private theorem value_shift :
    R.value (p+x) (n+y) s t =
      R.value p n s t * Weight.prod R.a x * Weight.prod R.b y := by
  rw [Units.value, Weight.prod_add, Weight.prod_add, Units.value]
  ac_rfl

variable [DecidableEq I]

omit [Fintype I] in
private theorem remove_le (hi : p i ≠ 0) : p - Pi.single i 1 ≤ p :=
  (le_add_of_nonneg_right (show 0 ≤ (Pi.single i 1 : I → ℕ) from fun _ => Nat.zero_le _)).trans_eq
    (Sector.restore_single hi)

variable (h : Control g v 0 hv le_rfl R L 0) (hR : Room g v R d r A B p n s t x y)
    (hj : y j ≠ 0)
include h hR hj

theorem plain_le (hi : p i ≠ 0) :
    counted g v ((p - Pi.single i 1) + x) (n + (y - Pi.single j 1)) s t * R.a i ≤
      mass g v * (d.factorial : ℝ) * weight R p n s t x y j := by
  have hf := hR.fits.reduce (add_le_add (remove_le hi) le_rfl) (add_le_add le_rfl (remove_le hj))
  have hc := counted_bound hf.pos (fun _ _ hu hz => h.at_rest hf hu hz)
  refine (mul_le_mul_of_nonneg_right hc (R.ha i)).trans_eq ?_
  rw [value_shift, weight, ← R.value_remove_p p n s t hi]
  ac_rfl

theorem active_le (hi : v i ≠ 0) :
    counted g v (p+x) (n + (y - Pi.single j 1)) (s + Pi.single i 1) t ≤
      mass g v * (d.factorial : ℝ) * weight R p n s t x y j * R.b i := by
  have hf := hR.fits.reduce le_rfl (add_le_add le_rfl (remove_le hj))
  have hc (u z : Bool × I) (hu : sheets (p+x) t u ≠ 0)
      (hz : sheets (n + (y - Pi.single j 1)) (s + Pi.single i 1) z ≠ 0) :
      response (double g v hv) 1 u z ≤ R.a u.2 * R.b z.2 := by
    rcases z with ⟨(_ | _), k⟩
    · change (s + Pi.single i 1 : I → ℕ) k ≠ 0 at hz
      rcases support_single hz with hs | rfl
      · exact h.at_rest hf hu hs
      exact (h.rest u (false, k)).trans_eq (by
        rw [hf.source _ _ (support_sheets hu) (.inl hi), mul_one])
    exact h.at_rest hf hu hz
  refine (counted_bound hf.pos hc).trans_eq ?_
  rw [R.value_add_s, value_shift, weight, ← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
