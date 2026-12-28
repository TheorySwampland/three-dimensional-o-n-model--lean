module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Retain

/-! Free-bridge hits at every lattice center. The endpoint margin
may be fixed arbitrarily before choosing the dyadic separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open Filter NonGaussian Qualification
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact
open Scaling.Thermal.Length (ends)
open scoped ENNReal Classical

variable {ν : State} {V : Annulus} {B i j N : ℕ} {p A K U : ℝ}

private theorem row (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hi : i + V.L ≤ j) (ho : Occupation ν V U N j)
    (hr : ∀ z, Replay ν V K N i j z (B * (2:ℝ)^i)) (z : Site) :
    ENNReal.ofReal (unit ν j) * (∑ e ∈ ends V.a V.A j z, hit N i z e) *
      ENNReal.ofReal (amplitude ν (2^i)) ≤
        ENNReal.ofReal (K * 21^3 * U * amplitude ν (2^j)) := by
  let P (u : Leg N) := visit V.a V.A j (2^i) z u = 1
  have hv := hr z (fun _ => True)
  simp only [and_true] at hv
  have he (x : Site) (hx : x ∈ around z (10*2^i)) :
      (marked ν N j x).read (Admitted V j z) ≤ U * amplitude ν (2^j) :=
    ((marked ν N j x).read_le fun _ hu => nearby_of_admitted hu hx (space hm hi)).trans (ho x)
  have hh := hv.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ he) hK)
  rw [nsmul_eq_mul,around_card] at hh
  have hc : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have h := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at h ⊢
    exact h
  have hq := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (mul_nonneg hU (amplitude_pos hν _).le)) hK)
  have hu : amplitude ν (2^i) * (ordinary ν N j).read P ≤ K * 21^3 * U * amplitude ν (2^j) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^i)^3)
    rw [← mul_assoc,← clock]
    exact hq.trans_eq (by ring)
  have hw := ENNReal.ofReal_le_ofReal hu
  have ht := hit_row ν V N i j z 0 (fun _ => True)
  simp only [and_true] at ht
  rw [Table.read_scale _ _ (amplitude_pos hν _).le] at hw
  unfold P at hw
  rw [ht,mul_comm] at hw
  exact hw

theorem hit_bound (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : TimeBound ν B K)
    (a A' : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ i j : ℕ, i+L ≤ j → ∀ᶠ N in atTop, ∀ z : Site,
      ENNReal.ofReal (unit ν j) * (∑ e ∈ ends a A' j z, hit N i z e) *
        ENNReal.ofReal (amplitude ν (2^i)) ≤ ENNReal.ofReal (C * amplitude ν (2^j)) := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (((B:ℝ)+20)/a) one_lt_two
  have hh := (div_lt_iff₀' ha).mp hL
  have hm : 20 ≤ a * 2^L := by linarith only [hh,Nat.cast_nonneg (α := ℝ) B]
  let V : Annulus := ⟨0,a,A',L,(by norm_num : (1:ℝ) ≤ 20).trans hm⟩
  obtain ⟨U,hU,ho⟩ := occupation (V := V) hν (by linarith only [hp]) hA hg hm
  have hr := retain (V := V) hν hB hK.le ht
    (show (B:ℝ) < a * 2^L by linarith only [hh])
  refine ⟨K * 21^3 * U,by positivity,L,fun i j hi => ?_⟩
  filter_upwards [hr i j hi,ho j (show L ≤ j by omega)] with N hr' ho'
  exact row (V := V) (i := i) (j := j) (B := B) hν hm hK.le hU.le hi ho' hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
