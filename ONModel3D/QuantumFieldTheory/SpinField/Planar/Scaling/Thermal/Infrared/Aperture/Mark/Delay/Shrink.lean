module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Sum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Endpoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Small

/-! The full trace of an ordinary bridge covers a negligible fraction
of the observation box. Keep a fixed positive endpoint margin until
the last estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Contact (unit region window word around around_card cube_upper)
open Length (ends)
open Current.Twist.Row.Aperture.Cover (away size size_pos far)
open Qualification (amplitude)
variable {j t d N : ℕ} {a U H ε : ℝ} {γ : ℕ → ℝ} {u : ℕ → ℕ}

theorem endpoint (V : Annulus) (N i : ℕ) (ha : a * 2^j ≤ (t:ℝ)) :
    (∑ z ∈ region V j, ∑ e ∈ window j, hit τ N i z e) ≤
      (∑ z ∈ region V j, ∑ e ∈ ends a (V.C+3) j z, hit τ N i z e) +
      ↑(2 * (box t).card) * (∑ e ∈ window j, ∑' w, word (Length.in_band τ.property).1.le N e w) := by
  let T (e : Site × Site) := around e.1 t ∪ around e.2 t
  let F (z : Site) (e : Site × Site) := if z ∈ T e then ∑' w, word (Length.in_band τ.property).1.le N e w else 0
  have h₁ (z : Site) (hz : z ∈ region V j) :
      (∑ e ∈ window j, hit τ N i z e) ≤
      (∑ e ∈ ends a (V.C+3) j z, hit τ N i z e) + ∑ e ∈ window j, F z e := by
    rw [ends,show box (2^j) ×ˢ box (2^j) = window j from rfl,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    by_cases hn : z ∈ T e
    · exact (hit_le τ N i z e).trans ((ite_eq_left hn).symm.le.trans
        (le_add_of_nonneg_left zero_le))
    rw [ite_eq_left (Finset.mem_filter.mp (away ha hz he hn)).2]
    exact le_add_of_nonneg_right zero_le
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  unfold F
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  have hs : (region V j).filter (fun z => z ∈ T e) ⊆ T e :=
    fun _ h => (Finset.mem_filter.mp h).2
  have hc : (T e).card ≤ 2 * (box t).card := by
    refine (Finset.card_union_le _ _).trans_eq ?_
    rw [around_card,around_card,two_mul]
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans hc)

private theorem margin (hU : 0 < U) (hd : 54 * U ≤ ((2:ℝ)^3)^d * ε) (hj : d ≤ j)
    (hu : ENNReal.ofReal (unit ν j) * (∑ e ∈ window j, ∑' w, word (Length.in_band τ.property).1.le N e w) ≤
      ENNReal.ofReal U) :
    ENNReal.ofReal (unit ν j) * (↑(2 * (box (2^(j-d))).card) *
      (∑ e ∈ window j, ∑' w, word (Length.in_band τ.property).1.le N e w)) ≤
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

theorem flat_hit (hb : Bounds) (h : Plateau γ u H) (hH : 0 < H)
    (a A : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ z : Site,
      ENNReal.ofReal (unit (XY.freeState (γ n)) (u n)) *
        (∑ e ∈ ends a A (u n) z, hit (row h n) N (u n-k) z e) ≤ ENNReal.ofReal ε := by
  obtain ⟨C,hC,L,hr⟩ := hit_bound hb a A ha
  have htend := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop L,htend.eventually_ge_atTop (C * Real.sqrt H / ε)]
    with k hk hk'
  filter_upwards [h.large.eventually (eventually_ge_atTop k),h.flat k,h.short.eventually_le_const one_pos] with n hn hw hm'
  have hd := Excursion.amplitude_drop (row h n) hH hn hw
  have hb := (div_le_iff₀ he).mp hk'
  have hm : C * amplitude (XY.freeState (γ n)) (2^(u n)) ≤ ε * amplitude (XY.freeState (γ n)) (2^(u n-k)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hd hC.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb ((Length.Return.Active.band (row h n)).amplitude_pos _).le
  filter_upwards [hr (row h n) (u n-k) (u n) (by omega) hm'] with N hN z
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    ((Length.Return.Active.band (row h n)).amplitude_pos (2^(u n-k)))).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul he.le]
  exact (hN z).trans (ENNReal.ofReal_le_ofReal hm)

theorem volume (hb : Bounds) (h : Plateau γ u H) (hH : 0 < H)
    (V : Annulus) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ENNReal.ofReal (unit (XY.freeState (γ n)) (u n)) *
        (∑ z ∈ region V (u n), ∑ e ∈ window (u n), hit (row h n) N (u n-k) z e) ≤
        ENNReal.ofReal (ε * ((2:ℝ)^(u n))^3) := by
  let D := 4 * Critical.slidingConstant * hb.c⁻¹
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) Critical.slidingConstant_pos) (inv_pos.mpr hb.hc)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (54 * D / (ε/2)) (show (1:ℝ) < 2^3 by norm_num)
  have hc := (div_lt_iff₀ (half_pos he)).mp hl
  let a := ((2:ℝ)^l)⁻¹
  have hgrows := h.large
  have hs := flat_hit hb h hH a (V.C+3) (by unfold a; positivity) (div_pos (half_pos he) (size_pos V))
  filter_upwards [hs] with k hk
  filter_upwards [hgrows.eventually (eventually_ge_atTop l),hk,h.short.eventually_le_const one_pos] with n hn hh hw
  have ha : a * 2^(u n) ≤ (↑(2^(u n-l):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two,pow_sub₀ 2 two_ne_zero hn,mul_comm]
  filter_upwards [hh] with N hN
  refine (mul_le_mul_right (endpoint (row h n) V N (u n-k) ha) _).trans ?_
  rw [mul_add]
  refine (add_le_add (far V (half_pos he) hN) (margin (row h n) hD hc.le hn (total (row h n) hb hw N))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,add_halves]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
