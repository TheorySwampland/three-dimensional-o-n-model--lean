module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Outer

/-! Use the same small ratio in all rows. The bounded set of
radii below its denominator is covered directly by the first-entrance
diagonal bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge
open Ring.Patch (fixed)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {g : Bridge.Graph V E} {p : V → Site} {P : Site → V} {x : V} {S : Finset V}
    {β H K : ℝ} {L L' s D : ℕ}

theorem Hit.enlarge (h : Hit g p P x S β K L s) (hL : L ≤ L') :
    Hit g p P x S β K L' s := by
  intro r hr hs z hz
  obtain ⟨hz,hu,hv⟩ := Finset.mem_filter.mp hz
  refine h r hr ((Nat.mul_le_mul_right r (Nat.add_le_add_right hL 4)).trans hs) z
    (Finset.mem_filter.mpr ⟨hz,hu,?_⟩)
  exact lt_of_le_of_lt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hL) (Nat.cast_nonneg _))) hv

def price (K : ℝ) (L : ℕ) := max (cost K L) (Wire.weight betaChi (L+4))

theorem price_pos (K : ℝ) (L : ℕ) : 0 < price K L := by
  have hd := Threshold.betaChi_pos
  have hm := positive (β := betaChi) ⟨hd,le_rfl⟩ (L+4)
  exact lt_of_lt_of_le (Real.sqrt_pos_of_pos (mul_pos (by positivity) hm)) (le_max_right _ _)

theorem weight_small (hb : β ∈ Set.Ioc 0 betaChi) (hs : s ≤ L+4) :
    Wire.weight β s ≤ Wire.weight betaChi (L+4) := by
  apply Real.sqrt_le_sqrt
  refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) _)
    ((mono hb hs).trans ?_) (positive hb s).le (by positivity)
  exact Finset.sum_le_sum fun i _ =>
    StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono hb.1.le hb.2 i

theorem Local.uniform (h : Local g p x S s) (ha : Arm g p S β H s)
    (hh : Hit g p P x S β K L s)
    (hb : β ∈ Set.Ioc 0 betaChi) (hH : 1 ≤ H) (hK : 0 ≤ K) (hL : 10 ≤ L)
    (hc : H^2 * slidingConstant ≤ (L:ℝ) + 4) (hd : 3*s ≤ D)
    (hS : ∀ i ∈ S, ∃ z ∈ box D, P z = i) :
    fixed g x S * Wire.weight β s ≤
      price K L * ∑ y ∈ box D, response g 1 x (P y) := by
  have hR : 0 ≤ ∑ y ∈ box D, response g 1 x (P y) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  rcases le_or_gt s (L+4) with hs|hs
  · rw [mul_comm]
    exact mul_le_mul ((weight_small hb hs).trans (le_max_right _ _))
      (fixed_sum g x S _ P hS) (fixed_nonneg ..) (price_pos _ _).le
  let r := s / (L+4)
  have hp : 0 < L+4 := by omega
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hs.le)
  have hl : (L+4)*r ≤ s := Nat.mul_div_le s _
  have hu : s ≤ 2*(L+4)*r := by
    have hh' := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self r)
    have he := Nat.mul_le_mul_right (L+4) (show r+1 ≤ 2*r by omega)
    rw [show 2*(L+4)*r = 2*r*(L+4) by ring]
    exact hh'.le.trans he
  have ht : r ≤ s := Nat.div_le_self _ _
  have hv := level_slide hb hr ht ((mul_le_mul_of_nonneg_right hc
    (Nat.cast_nonneg (α:=ℝ) r)).trans (show ((L:ℝ)+4)*r ≤ s by exact_mod_cast hl))
  exact (h.estimate ha hh hb hH hK hL hr hl hu hd hv).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
