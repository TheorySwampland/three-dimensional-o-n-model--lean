module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adding the measured displacement preserves the polynomial comparison
of the two scales. Their logarithmic windows and integer depths can then
be compared using the same constant. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary

open Asymptotics Filter Meet
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
  {u w a b : ι → ℝ} {y : ι → E} {k M : ℕ}

private theorem components (h : Small l y u) (M : ℕ) :
    ((fun s => ‖y s‖) =O[l] scale y u M) ∧ ((fun s => u s ^ M) =O[l] scale y u M) := by
  have he : error y u 0 M = scale y u M := by
    funext s
    simp only [error, scale, zero_add, pow_one]
  rw [← he]
  exact ⟨by simpa only [zero_add, pow_one] using h.power 0 M, h.speed_power 0 M⟩

private theorem window_bound (ha : PositiveScale l a) (hb : PositiveScale l b)
    (hab : (fun s => a s ^ k) =O[l] b) :
    ∃ L > (0 : ℝ), ∀ᶠ s in l, window b s ≤ L * window a s := by
  obtain ⟨C, hC, hbound⟩ := hab.exists_pos
  have hpos : 0 < 1 + |Real.log C| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  refine ⟨(k : ℝ) + (1 + |Real.log C|), add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hpos, ?_⟩
  filter_upwards [ha.pos, hb.pos, ha.large, hbound.bound] with s hsa hsb hlarge hs
  have hp : a s ^ k ≤ C * b s := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hsa.le k), Real.norm_of_nonneg hsb.le] using hs
  have hlog := Real.log_le_log (pow_pos hsa k) hp
  rw [Real.log_pow, Real.log_mul hC.ne' hsb.ne'] at hlog
  calc
    _ ≤ (k : ℝ) * window a s + (1 + |Real.log C|) := by
      unfold window
      linarith only [hlog, le_abs_self (Real.log C), Nat.cast_nonneg (α := ℝ) k]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hlarge hpos.le))

private theorem depth_bound {L : ℝ} {D : ℕ} (ha : PositiveScale l a) (hL : 0 ≤ L)
    (h : ∀ᶠ s in l, window a s ≤ L * window b s) (hD : 0 < D) :
    ∀ᶠ s in l, (depth a D s : ℝ) ≤ (2 * L) * depth b D s := by
  have hD₁ : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  filter_upwards [ha.upper_depth D, ha.large, h] with s hup hlarge hs
  calc
    _ ≤ ((D : ℝ) + 1) * window a s := hup
    _ ≤ (2 * (D : ℝ)) * window a s :=
      mul_le_mul_of_nonneg_right (by linarith only [hD₁]) (zero_le_one.trans hlarge)
    _ ≤ (2 * (D : ℝ)) * (L * window b s) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (2 * L) * ((D : ℝ) * window b s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower_depth b D s) (mul_nonneg zero_le_two hL)

theorem scale_bounds (hu : PositiveScale l u) (hw : PositiveScale l w) (hy : Tendsto y l (𝓝 0))
    (hk : 0 < k) (hM : 0 < M) (hwu : w =O[l] u) (huw : (fun s => u s ^ k) =O[l] w) :
    let a := scale y u M
    let b := scale y w M
    PositiveScale l a ∧ PositiveScale l b ∧ ((fun s => a s ^ k) =O[l] b) ∧
      ∃ L > (0 : ℝ),
        (∀ᶠ s in l, window a s ≤ L * window b s ∧ window b s ≤ L * window a s) ∧
        ∀ D : ℕ, 0 < D → ∀ᶠ s in l,
          (depth a D s : ℝ) ≤ L * depth b D s ∧ (depth b D s : ℝ) ≤ L * depth a D s := by
  let a := scale y u M
  let b := scale y w M
  have su : Small l y u := ⟨hy, hu.zero, hu.pos.mono fun _ h => h.le⟩
  have sw : Small l y w := ⟨hy, hw.zero, hw.pos.mono fun _ h => h.le⟩
  have ha : PositiveScale l a := su.positive hu.pos hM
  have hb : PositiveScale l b := sw.positive hw.pos hM
  obtain ⟨hya, hua⟩ := components su M
  obtain ⟨hyb, hwb⟩ := components sw M
  have hba : b =O[l] a := hya.add ((hwu.pow M).trans hua)
  have hyb' : (fun s => ‖y s‖ ^ k) =O[l] b :=
    (by simpa only [pow_one] using (norm_power hy (d := 1) (Nat.succ_le_of_lt hk)) :
      (fun s => ‖y s‖ ^ k) =O[l] fun s => ‖y s‖).trans hyb
  have hub : (fun s => (u s ^ M) ^ k) =O[l] b := by
    simpa only [← pow_mul, Nat.mul_comm M k] using (huw.pow M).trans hwb
  have hp : (fun s => a s ^ k) =O[l] fun s => ‖y s‖ ^ k + (u s ^ M) ^ k := by
    apply IsBigO.of_bound (2 ^ (k - 1))
    filter_upwards [hu.pos, ha.pos] with s hus has
    rw [Real.norm_of_nonneg (pow_nonneg has.le k),
      Real.norm_of_nonneg (add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (pow_nonneg hus.le _) _))]
    exact add_pow_le (norm_nonneg _) (pow_nonneg hus.le M) k
  have hab : (fun s => a s ^ k) =O[l] b := hp.trans (hyb'.add hub)
  obtain ⟨L₁, hL₁, h₁⟩ := window_bound hb ha (k := 1) (by simpa only [pow_one] using hba)
  obtain ⟨L₂, hL₂, h₂⟩ := window_bound ha hb hab
  let L := max L₁ L₂
  have hL : 0 < L := hL₁.trans_le (le_max_left _ _)
  have hwin : ∀ᶠ s in l, window a s ≤ L * window b s ∧ window b s ≤ L * window a s := by
    filter_upwards [h₁, h₂, ha.large, hb.large] with s hs₁ hs₂ has hbs
    exact ⟨hs₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hbs)),
      hs₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans has))⟩
  refine ⟨ha, hb, hab, 2 * L, mul_pos two_pos hL, ?_, ?_⟩
  · have hLL : L ≤ 2 * L := by linarith only [hL]
    filter_upwards [hwin, ha.large, hb.large] with s hs has hbs
    exact ⟨hs.1.trans (mul_le_mul_of_nonneg_right hLL (zero_le_one.trans hbs)),
      hs.2.trans (mul_le_mul_of_nonneg_right hLL (zero_le_one.trans has))⟩
  · intro D hD
    exact (depth_bound ha hL.le (hwin.mono fun _ hs => hs.1) hD).and
      (depth_bound hb hL.le (hwin.mono fun _ hs => hs.2) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary
end
