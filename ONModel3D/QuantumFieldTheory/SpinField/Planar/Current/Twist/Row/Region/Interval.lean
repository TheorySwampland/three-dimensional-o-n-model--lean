module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Comparison

/-! A terminal segment calculation starting at a prescribed
ordinary record. The length of the interval controls the margins,
the tolerated number of excluded records, and the number of
discarded initial factors. Neither endpoint has to be fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (count)
open Scaling.Thermal.Length (X dyadic_upper)
open Critical (slidingConstant slidingConstant_pos)
open NonGaussian.Charge (Regular)

variable {δ η C a α τ A c ε : ℝ} {l i n m N k g k₀ I J : ℕ}
local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

theorem select (hα : 0 < α) (hτ : 0 ≤ τ) (hτα : τ < α)
    (A : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ k : ℕ in atTop, ∀ k₀ J I g : ℕ, 1 ≤ g →
      ∀ᶠ N : ℕ in atTop, ∀ m n : ℕ, n-N ≤ m → m ≤ n → c * N ≤ ((n-m:ℕ):ℝ) →
        IsRecord χ (1+α) m → ∀ P : ℕ → Prop,
        (count {v | IsRecord χ (1+α) v ∧ ¬P v} (n-N) n:ℝ) ≤ ζ * N →
          ∃ L : List Budget.Segment, Admissible χ α k₀ k J (n-g) L ∧
            (∀ b ∈ L, b.long = true ∧ m+g ≤ b.u ∧ P b.v) ∧
            χ n - χ m - ((n:ℝ)-m) + A * L.length - totalCost χ 0 τ (L.drop I) ≤
              (α+ε)*((n:ℝ)-m) := by
  let B := Real.logb 2 slidingConstant
  have hx : Growth χ B := dyadic_upper ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hB := hx.nonneg
  have hd : 0 < 2+B := by positivity
  let ζ := (ε*c/2)/(2+B)
  refine ⟨ζ,by unfold ζ; positivity,?_⟩
  have ht : Tendsto (fun k : ℕ => (α-τ)*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hτα)
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop (B/2+A)] with k hk hpay
  intro k₀ J I g hg
  let D := (2+B)*(2*(g:ℝ)+k)+I*((k:ℝ)+B/2)
  have hl : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(hl.const_mul_atTop hc).eventually_ge_atTop g,
    (hl.const_mul_atTop (by positivity : 0 < ε*c/2)).eventually_ge_atTop D]
    with N h₀ h₁ m n hm hmn hd' hr P hP
  have hgap : m+g ≤ n := by
    have : g ≤ n-m := Nat.cast_le.mp (h₀.trans hd')
    omega
  obtain ⟨L,hL,he,hcost⟩ := Row.Segment.padded hx hα hτ hk hpay hr hg hgap P k₀ J I
  refine ⟨L,hL,he,hcost.trans ?_⟩
  let E := {v | IsRecord χ (1+α) v ∧ ¬ P v}
  have h₂ : (2+B) * count E m n ≤ ε*c/2 * N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
      (Row.Segment.count_inside E hm le_rfl)).trans hP) hd.le).trans_eq ?_
    rw [← mul_assoc,show (2+B)*ζ = ε*c/2 from mul_div_cancel₀ _ hd.ne']
  rw [Nat.cast_sub hmn] at hd'
  change α * ((n:ℝ)-m) + (2+B)*(2*g+k+(count E m n:ℝ)) + I*((k:ℝ)+B/2) ≤ _
  unfold D at h₁
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hd' hε.le]


theorem estimate (hl : 4 ≤ l) (hC : 1 ≤ C) (hη : δ ≤ η)
    (ha : 0 < a) (ha' : a ≤ 1/2)
    (hα : 0 < α) (hαδ : α < δ) (hτ : 0 ≤ τ) (hτα : τ < α) (A : ℝ)
    (ht : ∀ ζ > (0:ℝ), ∃ᶠ k : ℕ in atTop,
      ∃ k₀ J I g : ℕ, ∃ D : ℝ, 1 ≤ g ∧ 0 ≤ D ∧ ∀ᶠ r : ℕ in atTop,
      ∀ i n : ℕ, n-i = r → Regular (X betaChi) (1+η) C (2^i) → Peak l i n δ →
        let N := ⌊a*(r:ℝ)⌋₊
        ∃ P : ℕ → Prop, (count {v | IsRecord χ (1+α) v ∧ ¬P v} (n-N) n:ℝ) ≤ ζ*N ∧
          ∀ m : ℕ, n-N ≤ m → g ≤ m → m+g ≤ n → IsRecord χ (1+α) m →
          ∀ L : List Budget.Segment, Admissible χ α k₀ k J (n-g) L →
            (∀ b ∈ L, b.long = true ∧ m+g ≤ b.u ∧ P b.v) →
            ∃ U : ℝ, U ≤ (2:ℝ)^(A * L.length) ∧
              value l n / value l m ≤
                D * U * ((↑(2^m:ℕ):ℝ) / ↑(2^n:ℕ)) * (X betaChi (2^n) / X betaChi (2^m)) *
                  ((L.drop I).map (Long.cost ν τ k)).prod) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i n : ℕ, i ≤ n →
      Regular (X betaChi) (1+η) C (2^i) →
      value l n ≤ K * ((2:ℝ)^(n-i))^δ * value l i := by
  let ε := (δ-α)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hαδ)
  have hδ : 0 < δ := hα.trans hαδ
  have h₀ : 0 < δ-(α+ε) := by unfold ε; linarith only [hαδ]
  obtain ⟨c,hc,d,hstart⟩ := start hl hα hαδ hη hC ha (by linarith only [ha'])
  obtain ⟨ζ,hζ,hsel⟩ := select hα hτ hτα A hc hε
  obtain ⟨k,⟨k₀,J,I,g,D,hg,hD,htrans⟩,hs⟩ := ((ht ζ hζ).and_eventually hsel).exists
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (D*(4*slidingConstant)) one_lt_two
  have hn := tendsto_nat_floor_mul_atTop a ha
  have h₁ := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop).comp hn
  have h₂ := h₁.const_mul_atTop hc
  have h₃ := h₂.const_mul_atTop h₀
  have he : ∀ᶠ r : ℕ in atTop, ∀ i n, n-i = r →
      Regular (X betaChi) (1+η) C (2^i) → ¬Peak l i n δ := by
    filter_upwards [eventually_ge_atTop d,htrans,hn.eventually (hs k₀ J I g hg),
      hn.eventually_ge_atTop g,h₂.eventually_ge_atTop g,h₃.eventually_ge_atTop q]
      with r hd hr hp hn' h₂' h₃' i n hi hx hrec
    let N := ⌊a*(r:ℝ)⌋₊
    obtain ⟨P,hP,hpaid⟩ := hr i n hi hx hrec
    have ht' := hstart i n (by have := hrec.le; omega) hx hrec
    rw [hi] at ht'
    obtain ⟨m,_,hm,hm',hc',hrecord,hlo⟩ := ht'
    have hmg : m+g ≤ n := by
      have : g ≤ n-m := Nat.cast_le.mp (h₂'.trans hc')
      omega
    have hgm : g ≤ m := by
      have hs' : (N:ℝ) ≤ a*r := Nat.floor_le (by positivity)
      have : 2*N ≤ r := by
        exact_mod_cast (show 2*(N:ℝ) ≤ r by
          linarith only [hs',mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) r)])
      change g ≤ N at hn'
      change n-N ≤ m at hm
      omega

    obtain ⟨L,hL,hgood,hcost⟩ := hp m n hm hm' hc' hrecord P hP
    obtain ⟨U,hU,hpaid'⟩ := hpaid m hm hgm hmg hrecord L hL hgood
    have hu := Row.Segment.comparison (one_le_pow₀ one_le_two)
      (Nat.log_pow (by decide : 1 < 2) n).symm hL (fun b hb => (hgood b hb).1)
      hcost hD hU hpaid'
    apply hq.not_ge
    rw [← Real.rpow_natCast]
    rw [Nat.cast_sub hm'] at hc'
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (h₃'.trans (mul_le_mul_of_nonneg_left hc' h₀.le))).trans ?_
    rw [sub_mul,Real.rpow_sub two_pos,div_le_iff₀ (by positivity)]
    rw [← Real.rpow_natCast_mul two_pos.le,Nat.cast_sub hm',mul_comm _ δ] at hlo
    exact hlo.trans hu
  obtain ⟨d',hd'⟩ := eventually_atTop.mp he
  refine ⟨128^d',one_le_pow₀ (by norm_num),fun i n hin hs =>
    criterion (by omega) hδ.le hin ?_⟩
  intro j _ h
  by_contra! hgap
  exact hd' _ hgap.le _ _ rfl hs h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
