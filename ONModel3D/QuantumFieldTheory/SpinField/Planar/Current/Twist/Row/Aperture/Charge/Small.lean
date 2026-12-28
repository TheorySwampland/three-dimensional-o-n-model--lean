module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Witness

/-! A shrinking neighborhood of an ordinary bridge occupies a
vanishing fraction of the observation volume along a flat sequence.
First remove a fixed small margin around either endpoint. Then
shrink the visited cube at fixed margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open Filter NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact (unit TimeBound Flat Concentrated Annulus window region word cube_upper)
open Scaling.Thermal.Length (ends)
open scoped ENNReal

variable {ν : State} {p A K H U ε : ℝ} {B j N d : ℕ} {u : ℕ → ℕ}

private theorem margin (hU : 0 < U) (hd : 54 * U ≤ ((2:ℝ)^3)^d * ε) (hj : d ≤ j)
    (hu : ENNReal.ofReal (unit ν j) * (∑ e ∈ window j, ∑' w, word betaChi_pos.le N e w) ≤
      ENNReal.ofReal U) :
    ENNReal.ofReal (unit ν j) * (↑(2 * (box (2^(j-d))).card) *
      (∑ e ∈ window j, ∑' w, word betaChi_pos.le N e w)) ≤
      ENNReal.ofReal (ε * ((2:ℝ)^j)^3) := by
  rw [mul_left_comm]
  refine (mul_le_mul_right hu _).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hc := cube_upper 1 (t := 2^(j-d)) (one_le_pow₀ one_le_two)
  norm_num at hc
  rw [Nat.cast_mul,Nat.cast_two]
  calc
    _ ≤ 2 * (27 * ((2:ℝ)^(j-d))^3) * U := by gcongr
    _ = 54 * U * ((2:ℝ)^(j-d))^3 := by ring
    _ ≤ (((2:ℝ)^3)^d * ε) * ((2:ℝ)^(j-d))^3 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by
      rw [mul_comm _ ε,mul_assoc,← pow_mul,mul_comm 3 d,pow_mul,
        ← mul_pow,← pow_add,Nat.add_sub_of_le hj]

private noncomputable def size (V : Annulus) : ℝ := (2*↑(V.C+2:ℕ)+1:ℝ)^3

private theorem size_pos (V : Annulus) : 0 < size V := by unfold size; positivity

private theorem far (V : Annulus) (he : 0 < ε) {f : Site → ℝ≥0∞}
    (hf : ∀ z, ENNReal.ofReal (unit ν j) * f z ≤ ENNReal.ofReal (ε / size V)) :
    ENNReal.ofReal (unit ν j) * (∑ z ∈ region V j, f z) ≤
      ENNReal.ofReal (ε * ((2:ℝ)^j)^3) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun z _ => hf z)).trans ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hs := size_pos V
  have hc : ((region V j).card : ℝ) ≤ size V * ((2:ℝ)^j)^3 := by
    have h := cube_upper (V.C+2) (t := 2^j) (one_le_pow₀ one_le_two)
    rw [Nat.cast_pow,Nat.cast_two] at h
    exact h
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ε / size V)).trans_eq ?_
  field_simp

theorem small (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : TimeBound ν B K)
    (V : Annulus) (hH : 0 < H) (hf : Flat ν u H) (hc : Concentrated ν u) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ENNReal.ofReal (unit ν (u n)) *
        (∑ z ∈ region V (u n), ∑ e ∈ window (u n), hit N (u n-k) z e) ≤
        ENNReal.ofReal (ε * ((2:ℝ)^(u n))^3) := by
  obtain ⟨D,hD,hu⟩ := total hν hp hA hg
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (54 * D / (ε/2)) (show (1:ℝ) < 2^3 by norm_num)
  have hb := (div_lt_iff₀ (half_pos he)).mp hl
  let a := ((2:ℝ)^l)⁻¹
  have hgrows := hc.increasing.tendsto_atTop
  have hs := flat_hit hν hp hA hg hB hK ht a (V.C+3) (by unfold a; positivity) hH hf
    hgrows (div_pos (half_pos he) (size_pos V))
  filter_upwards [hs] with k hk
  filter_upwards [hgrows.eventually (eventually_ge_atTop l),hk] with n hn h
  have ha : a * 2^(u n) ≤ (↑(2^(u n-l):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two,pow_sub₀ 2 two_ne_zero hn,mul_comm]
  filter_upwards [h] with N hN
  refine (mul_le_mul_right (endpoint V N (u n-k) ha) _).trans ?_
  rw [mul_add]
  refine (add_le_add (far V (half_pos he) hN) (margin hD hb.le hn (hu N _))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
