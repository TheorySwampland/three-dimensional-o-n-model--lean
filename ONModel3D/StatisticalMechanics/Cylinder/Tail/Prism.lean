module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Row
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Window
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Upper
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! Apply the polynomial bounds on prisms with one fixed integer
aspect ratio. Both the wide logarithmic window and the scaled shape
window are covered by the same estimate on a physical sign law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open Filter MeasureTheory
open Excess (lower upper)
open Shape (widths width_pos)
open Resistance (wide)
open Cylinder.Sign (period Space)

variable {N L : ℕ+} {β ρ m δ h₀ : ℝ} {q r : ℕ} [NeZero r]

abbrev length (r : ℕ) [NeZero r] (L : ℕ+) : ℕ+ :=
  ⟨r * L.val,Nat.mul_pos (NeZero.pos r) L.pos⟩

theorem prism (r : ℕ) [NeZero r] (hL : Even L.val) :
    Selected.Size r L (length r L) L L := by
  have hr := Nat.le_mul_of_pos_left L.val (NeZero.pos r)
  exact ⟨hL.mul_left r,hL,hL,hr,le_rfl,le_rfl,le_rfl,hr,hr⟩

private theorem wide_small (r : ℕ) [NeZero r] (hh : 0 < h₀) :
    ∀ᶠ L in widths, wide L ≤ h₀ * (Fintype.card (Space r L) : ℝ) := by
  filter_upwards [Skew.width_limit.eventually_ge_atTop (1/h₀)] with L hL
  have hu := (div_le_iff₀ hh).mp hL
  have h₁ : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  rw [wide,Shape.card_period]
  calc
    _ ≤ (L.val:ℝ) * L.val := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_self_iff.mpr (.inr h₁)) (Nat.cast_nonneg _)
    _ ≤ h₀ * (L.val:ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (L.val:ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hr) hh.le

theorem Envelope.radial_wide (he : Envelope N β r 32) : Radial.TailOn N β r wide := by
  obtain ⟨C,K,h₀,hC,hK,hh,h⟩ := he
  refine ⟨C,row K,hC,row_pos hK,?_⟩
  filter_upwards [h.filter_mono Shape.widths_le,Shape.even,wide_small r hh] with
    L hL hev hw H hH
  let V := (Fintype.card (Space r L) : ℝ)
  have hV : 0 < V := by unfold V; positivity
  have hp : 0 ≤ H :=
    (mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast L.pos))).trans hH.1
  have hu : H/V ≤ h₀ := (div_le_iff₀ hV).mpr (hH.2.trans hw)
  have hl : C * Real.log L.val ≤ H/V * V := by rw [div_mul_cancel₀ _ hV.ne']; exact hH.1
  exact (hL _ _ _ (prism r hev) _ (div_nonneg hp hV.le) hu hl).conditional hK

theorem Envelope.shape_decay (he : Envelope N β r q) (hρ : 0 < ρ) (hm : 0 < m)
    (hd : δ < 1) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ L in widths,
      ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
        Decay N (length r L) L L β (Shape.field L ρ m t) q K := by
  obtain ⟨C,K,h₀,hC,hK,hh,h⟩ := he
  have hp := Shape.drive_pos hρ hm r
  refine ⟨K,hK,?_⟩
  filter_upwards [h.filter_mono Shape.widths_le,Shape.even,
    upper_small hρ hm two_pos hd.le hh,Radial.log_le hC hp (sub_pos.mpr hd)] with
    L hL hev hu hl t ht
  have ht' := (Excess.lower_pos _ _).trans_le ht.1
  refine hL _ _ _ (prism r hev) _ (Shape.field_pos L hρ hm ht').le (hu t ht.2) ?_
  change C * Real.log L.val ≤ Shape.field L ρ m t *
    (Fintype.card (Periodic.T (r * L.val) L) : ℝ)
  rw [Shape.field_eq,mul_right_comm _ t,Shape.scale_card,mul_assoc]
  rw [← Shape.width_weight] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.1
    (width_pos L).le) hp.le)

theorem Envelope.shape (he : Envelope N β r 32) (hρ : 0 < ρ) (hm : 0 < m)
    (hd : δ < 1) : ∃ K > (0:ℝ), ∀ᶠ L in widths,
      ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
        Conditional.Tail (Shape.ensemble N L β ρ m r t)
          (Sign.action β (period r L) (Shape.field L ρ m t)) K := by
  obtain ⟨K,hK,h⟩ := he.shape_decay hρ hm hd
  refine ⟨row K,row_pos hK,?_⟩
  filter_upwards [h] with L hL t ht
  exact (hL t ht).conditional hK

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
end
