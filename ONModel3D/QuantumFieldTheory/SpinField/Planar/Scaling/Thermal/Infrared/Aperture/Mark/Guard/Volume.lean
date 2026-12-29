module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard.Volume.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Whole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Shrink
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the endpoint margin as a dyadic function of the gap.
Its cube pays for the two short endpoint pieces. For the remaining
endpoints the six powers of the mark estimate leave a geometric gain.
Both bounds hold before taking the limit in the free volume. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Scaling.Record
open Contact (Annulus unit window)
open scoped ENNReal Classical

open Current.Twist.Row.Aperture.Cover (size size_pos far)
open Current.Twist.Row.Aperture.Late (tube)
open Length (ends)

private theorem root_le {d n : ℕ} (hn : d ≤ 16*n) :
    ((2:ℝ)^d)^(1/16:ℝ) ≤ 2^n := by
  rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast _ n]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have hh : (d:ℝ) ≤ 16*n := by exact_mod_cast hn
  linarith

private theorem prices (d : ℕ) :
    let k := d/32
    let D := ((2:ℝ)^d)^(1/16:ℝ)
    D ≤ ((2:ℝ)^3)^k * 2^3 ∧
      (((2:ℝ)^(k+5))^6 / (2:ℝ)^d) * D ≤ ((2:ℝ)^5)^6 := by
  intro k D
  have hh : 32*k ≤ d ∧ d < 32*k+32 := by unfold k; omega
  constructor
  · rw [← pow_mul,← pow_add]
    exact root_le (by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (root_le (show d ≤ 16*(d-6*k) by omega))
    (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

private theorem far_hit (h : Bounds) :
    ∃ C > (0:ℝ), ∀ A : ℝ, ∀ τ : Length.Band, ∀ i j : ℕ, i ≤ j →
      (2:ℝ)^j * m τ ≤ 1 → ∀ᶠ N in atTop, ∀ z : Site,
        ENNReal.ofReal (unit (XY.freeState τ) j) *
          (∑ e ∈ ends (((2:ℝ)^((j-i)/32))⁻¹) A j z, Delay.hit τ N i z e) ≤
          ENNReal.ofReal (C * ((2:ℝ)^(j-i))^(-(1/16:ℝ))) := by
  obtain ⟨C,hC,hprice⟩ := price h
  let U := 4 * Critical.slidingConstant * h.c⁻¹
  have hU : 0 < U := mul_pos (mul_pos (by norm_num) Critical.slidingConstant_pos) (inv_pos.mpr h.hc)
  refine ⟨C * ((2:ℝ)^5)^6 + U * 2^5,by positivity,fun A b i j hij hw => ?_⟩
  let k := (j-i)/32
  let a := ((2:ℝ)^k)⁻¹
  let D := ((2:ℝ)^(j-i))^(1/16:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hm : 20 ≤ a * 2^(k+5) := by
    rw [pow_add,← mul_assoc,show a * 2^k = 1 from inv_mul_cancel₀ (by positivity),one_mul]
    norm_num
  let V : Annulus := ⟨0,a,A,k+5,(by norm_num : (1:ℝ) ≤ 20).trans hm⟩
  simp only [Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^(j-i)),← div_eq_mul_inv]
  by_cases hd : i+k+5 ≤ j
  · filter_upwards [hprice V hm b i j (by exact hd) hw] with N hn z
    refine (hn z).trans (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hD).mpr ?_))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (prices (j-i)).2 hC.le).trans
      (le_add_of_nonneg_right (by positivity))
  refine Eventually.of_forall fun N z => ?_
  refine le_trans ?_ ((Delay.total b h hw N).trans (ENNReal.ofReal_le_ofReal ?_))
  · apply mul_le_mul_right
    refine (Finset.sum_le_sum (fun e _ => Delay.hit_le b N i z e)).trans ?_
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change U ≤ _
  rw [le_div_iff₀ hD]
  exact (mul_le_mul_of_nonneg_left (root_le (by unfold k at hd; omega : j-i ≤ 16*5)) hU.le).trans
    (le_add_of_nonneg_left (by positivity))

theorem volume (h : Bounds) (V : Annulus) :
    ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < C ∧
    ∀ τ : Length.Band, ∀ i j : ℕ, i ≤ j → (2:ℝ)^j * m τ ≤ 1 → ∀ᶠ N in atTop,
      Delay.whole τ j N (fun s => Current.Twist.Row.Aperture.Chosen.volume j (tube V i j s)) ≤
        ENNReal.ofReal (C * ((2:ℝ)^(j-i))^(-γ)) := by
  obtain ⟨C,hC,hf⟩ := far_hit h
  let U := 4 * Critical.slidingConstant * h.c⁻¹
  have hU : 0 < U := mul_pos (mul_pos (by norm_num) Critical.slidingConstant_pos) (inv_pos.mpr h.hc)
  have hs := size_pos V
  refine ⟨1/16,size V * C + 54 * U * 2^3,by norm_num,by norm_num,by positivity,
    fun b i j hij hw => ?_⟩
  let k := (j-i)/32
  let δ := ((2:ℝ)^(j-i))^(-(1/16:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : k ≤ j := by unfold k; omega
  have ha : ((2:ℝ)^k)⁻¹ * 2^j ≤ (↑(2^(j-k):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two,pow_sub₀ 2 two_ne_zero hk,mul_comm]
  have hm : 54 * U ≤ ((2:ℝ)^3)^k * (54 * U * 2^3 * δ) := by
    have he := (prices (j-i)).1
    unfold δ
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv (54*U*2^3),← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_left_comm _ (54*U)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  filter_upwards [hf (V.C+3) b i j hij hw,eventually_ge_atTop ((V.C+2)*2^j)] with N hN hr
  refine Delay.whole_tube b hr (by positivity) ?_
  refine (mul_le_mul_right (Delay.endpoint b V N i ha) _).trans ?_
  rw [mul_add]
  have ht := far (f := fun z => ∑ e ∈ ends (((2:ℝ)^k)⁻¹) (V.C+3) j z, Delay.hit b N i z e)
    (ν := XY.freeState b) (j := j) V
    (show 0 < size V * C * δ by positivity) (fun z => by
      rw [mul_assoc, mul_div_cancel_left₀ _ hs.ne']
      exact hN z)
  refine (add_le_add ht (Delay.margin b hU hm hk (Delay.total b h hw N))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,← add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard
end
