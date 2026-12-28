module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Small.Hit
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Sum the finite-volume estimate over all endpoints. The short
rows are paid in the same susceptibility as the large box, while the
remaining bound loses four powers of the intermediate radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small

open Critical Filter StatisticalMechanics.PhaseDiagram Newton.Contact
open scoped ENNReal

variable {r d j : ℕ}

theorem sum (b : Band) (j : ℕ) (z : Site) (hr : 1 ≤ r) (hrd : 2*r ≤ d) :
    ∀ᶠ N in atTop, one (nonneg b) j (touches (N := N) r z) ≤ ENNReal.ofReal
      (2 * ((box (10*d)).card * (4 * slidingConstant * X b (2^j))) +
        ((box (2^j)).card : ℝ)^2 * rate b r d) := by
  have h := (eventually_all_finset (box (2^j))).mpr fun x _ =>
    (eventually_all_finset (box (2^j))).mpr fun y _ => split_toll b x y z hr hrd
  filter_upwards [h] with N hN
  refine (one_le (nonneg b) (fun _ _ _ _ =>
    add_nonneg (add_nonneg (local_nonneg ..) (local_nonneg ..)) (rate_pos b hr hrd).le)
    hN).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := Finset.sum_comm (s := box (2^j)) (t := box (2^j)) (f := localCost b z d)
  have hu := local_sum b z d (show 1 ≤ (2 : ℕ)^j from one_le_pow₀ one_le_two)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [two_mul,sq,mul_assoc ((box (2^j)).card : ℝ)]
  exact add_le_add (add_le_add hu (hs.symm.le.trans hu)) le_rfl

theorem rate_upper (b : Band) (hr : 1 ≤ r) (hrd : 2*r ≤ d) (hd : d ≤ 2^j) :
    rate b r d ≤ 1200 * (r : ℝ) / d *
      (pointDecayConstant * (X b (2^j) / (d : ℝ)^3)) := by
  have hb := in_band b.property
  refine mul_le_mul_of_nonneg_left
    ((Record.Axis.regular_upper (free_regular hb) (by omega : 1 ≤ d)).trans
      (mul_le_mul_of_nonneg_left ?_ pointDecayConstant_pos.le)) (by positivity)
  exact div_le_div_of_nonneg_right (mono hb hd) (by positivity)

noncomputable def price :=
  2 * (21 ^ 3 * (4 * slidingConstant)) + 27 ^ 2 * (1200 * pointDecayConstant)

theorem price_pos : 0 < price := by
  have hp := pointDecayConstant_pos
  have hs := slidingConstant_pos
  unfold price
  positivity

private theorem price_le {s m X : ℝ} (hs : 0 < s) (hm : 1 ≤ m) (hX : 0 < X) :
    2 * (21 ^ 3 * (s*m^4)^3 * (4 * slidingConstant * X)) +
      (27 * (s*m^5)^3)^2 * (1200*s / (s*m^4) * (pointDecayConstant * (X / (s*m^4)^3))) ≤
        price / m * ((s*m^5)^3 * X) := by
  have hp := zero_lt_one.trans_le hm
  have hk := slidingConstant_pos
  rw [price,add_div,add_mul]
  refine add_le_add ?_ (le_of_eq (by field_simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hp
      (le_self_pow₀ hm (by decide : (3 : ℕ) ≠ 0))) (by positivity))
  exact le_of_eq (by field_simp)

theorem cost (b : Band) (i k : ℕ) (z : Site) (hk : 1 ≤ k) :
    ∀ᶠ N in atTop, one (nonneg b) (i+5*k) (touches (N := N) (2^i) z) ≤
      ENNReal.ofReal (price / 2^k * full b (i+5*k)) := by
  let s := (2 : ℕ)^i
  let d := (2 : ℕ)^(i + 4*k)
  let R := (2 : ℕ)^(i + 5*k)
  have hs : 1 ≤ s := one_le_pow₀ one_le_two
  have hd : 1 ≤ d := one_le_pow₀ one_le_two
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  have he : 2*s ≤ d := by
    unfold s d
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : d ≤ R := Nat.pow_le_pow_right (by decide) (show i+4*k ≤ i+5*k by omega)
  have hc := StatisticalMechanics.Stiffness.Compact.box_card_le 10 hd
  have hc' := StatisticalMechanics.Stiffness.Compact.box_card_le 1 hR
  norm_num at hc hc'
  have hx := positive (in_band b.property) R
  have hc'' := slidingConstant_pos
  filter_upwards [sum b (i+5*k) z hs he] with N hN
  refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ 4 * slidingConstant * X b R)) zero_le_two)
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 2) (rate_upper b hs he hl)
      (rate_pos b hs he).le (sq_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower b (i+5*k))
    (div_nonneg price_pos.le (by positivity)))
  have hh := price_le (s := (s : ℝ)) (m := (2 : ℝ)^k) (Nat.cast_pos.mpr hs)
    (one_le_pow₀ one_le_two) hx
  have hd' : (d:ℝ) = s * ((2:ℝ)^k)^4 := by
    simp only [d,s,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,pow_add,mul_comm (4 : ℕ),pow_mul]
  have hR' : (R:ℝ) = s * ((2:ℝ)^k)^5 := by
    simp only [R,s,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,pow_add,mul_comm (5 : ℕ),pow_mul]
  rw [← hd',← hR',show (21:ℝ)^3 = 9261 by norm_num] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small
