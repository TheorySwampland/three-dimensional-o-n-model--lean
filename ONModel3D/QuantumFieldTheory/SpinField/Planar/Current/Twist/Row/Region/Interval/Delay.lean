module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay.Joint

/-! A single physical witness excludes the earlier label estimates
in the terminal fraction of an interval record. The delay is chosen
for each fixed label constant before selecting the interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval

open Filter NonGaussian NonGaussian.Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Weak (level)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (discount)
open Critical (slidingConstant slidingConstant_pos)
open NonGaussian.Charge (Regular)

variable {l L B i j n : ℕ} {δ η ξ c d a C M : ℝ}

theorem budget (hl : 1 ≤ l) (hδ : 0 < δ) (ha : 12*a ≤ δ) (hC : 0 ≤ C) :
    ∃ D : ℕ, ∀ i n : ℕ, i+D ≤ n → Peak l i n δ → ∀ j ≤ n,
      ((n-j:ℕ):ℝ) ≤ a*((n-i:ℕ):ℝ) →
      C * ((↑(2^n:ℕ):ℝ)/↑(2^j:ℕ))^6 < value l n := by
  have he := (tendsto_rpow_atTop (half_pos hδ)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (he.eventually_gt_atTop C)
  refine ⟨D,fun i n hn h j hj hgap => ?_⟩
  have hu : ((↑(2^n:ℕ):ℝ)/↑(2^j:ℕ))^6 ≤ ((2:ℝ)^(n-i))^(δ/2) := by
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,quotient hj,← Real.rpow_natCast_mul two_pos.le,
      ← pow_mul,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hgap,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (n-i))]
  have hh : C < ((2:ℝ)^(n-i))^(δ/2) := hD (n-i) (by omega)
  refine (mul_le_mul_of_nonneg_left hu hC).trans_lt
    ((mul_lt_mul_of_pos_right hh (by positivity)).trans_le ?_)
  rw [← Real.rpow_add (by positivity),add_halves]
  exact h.power hl

theorem Peak.monotone (h : Peak l i n δ) (hδ : 0 ≤ δ) (hi : i ≤ j) (hj : j ≤ n) :
    value l j ≤ value l n := by
  have h₀ : (2:ℝ)^j / 2^n ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_right₀ one_le_two hj)
  exact (h.before j hi hj).trans (mul_le_of_le_one_left (zero_le_one.trans h.high.le)
    (Real.rpow_le_one (by positivity) h₀ hδ))

theorem scale (hB : 6 ≤ B) (M : ℝ) (L : ℕ) :
    ∃ R : ℕ, width L ≤ R ∧ B ≤ R ∧ ∀ δ ≥ (0:ℝ), ∀ n j : ℕ,
      Regular (X betaChi) (1+δ) M (2^n) → R*2^j ≤ 2^n →
      separated B L (2^n) (2^j) := by
  let A := 2 * ((L:ℝ)+3)^2 * slidingConstant
  have hA : 0 < A := by have := slidingConstant_pos; unfold A; positivity
  have hp := portion_pos (show 1 ≤ B by omega)
  obtain ⟨k,hk⟩ := exists_nat_gt (A*M / (portion B/8))
  let R := max k (max (width L) B)
  have h₀ : B ≤ R := (le_max_right ..).trans (le_max_right ..)
  refine ⟨R,(le_max_left ..).trans (le_max_right ..),h₀,?_⟩
  intro δ hδ n j hr he
  have ht := (Nat.le_mul_of_pos_left (2^j) (by omega : 0 < R)).trans he
  have hc := hr _ (one_le_pow₀ one_le_two) ht
  have hX := positive (β := betaChi) ⟨betaChi_pos,le_rfl⟩ (2^n)
  have hu : A*M ≤ portion B/8 * R :=
    (div_le_iff₀' (by positivity : 0 < portion B/8)).mp
      (hk.le.trans (Nat.cast_le.mpr (le_max_left ..)))
  have hd : A*M*((↑(2^j:ℕ):ℝ)/↑(2^n:ℕ))^(1+δ) ≤ portion B/8 := by
    have hv := Real.rpow_le_rpow_of_exponent_ge (by positivity :
      0 < (↑(2^j:ℕ):ℝ)/↑(2^n:ℕ)) ((div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr ht)) (le_add_of_nonneg_right hδ : 1 ≤ 1+δ)
    rw [Real.rpow_one] at hv
    refine (mul_le_mul hu hv (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,← mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast he))
  change A * X betaChi _ ≤ _
  refine (mul_le_mul_of_nonneg_left hc hA.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd hX.le


theorem Peak.pay (h : Peak l i n δ) (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hi : i ≤ j) (hj : j ≤ n) {D : ℝ}
    (hcost : 4 / allowance c * ((↑(2^n:ℕ):ℝ)/↑(2^j:ℕ))^6 < value l n)
    (hgain : 4 * discount c d ξ D L < ((↑(2^n:ℕ):ℝ)/↑(2^j:ℕ))^(1/6:ℝ)) :
    Jump.ceiling c d ξ D (2 * value l j) L (2^n) (2^j) ≤ (value l n+1)/2 := by
  have hm := h.monotone hδ hi hj
  have hp := value_ge hl j
  rw [Jump.ceiling,max_le_iff]
  refine ⟨?_,?_⟩
  · refine (le_of_eq (show 2 / allowance c * ((↑(2^n:ℕ):ℝ)/↑(2^j:ℕ))^6 =
      (4 / allowance c * ((↑(2^n:ℕ):ℝ)/↑(2^j:ℕ))^6)/2 by ring)).trans ?_
    exact div_le_div_of_nonneg_right (hcost.le.trans (le_add_of_nonneg_right zero_le_one))
      zero_le_two
  have he := (div_lt_one (by positivity)).mpr hgain
  rw [Real.rpow_neg (by positivity)]
  refine le_trans (le_of_eq ?_)
    ((mul_le_of_le_one_left (by positivity : 0 ≤ value l j/2) he.le).trans ?_)
  · ring
  linarith only [hm]

theorem joint (hl : 4 ≤ l) (hδ : 0 < δ) (hη : δ ≤ η) (hC : 1 ≤ C)
    (ha : 12*a ≤ δ) (hL : 6 ≤ L) (hl' : l < L) (hB : 6 ≤ B)
    (hb : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (hc : 0 < c)
    (he : ∀ t : ℕ, 1 ≤ t → 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤
      c/2 * level betaChi t^2)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (H : ℕ → ℝ) (hH : ∀ k, 0 < H k) :
    ∃ D : ℕ, ∃ d : ℕ → ℕ, ∀ i n : ℕ, i+D ≤ n →
      Regular (X betaChi) (1+η) C (2^i) → Peak l i n δ →
      ∃ᶠ P : Side in atTop, Witness P l (2^n) ((value l n+1)/2) ∧
      ∀ k j : ℕ, i ≤ j → j+d k ≤ n → ((n-j:ℕ):ℝ) ≤ a * ((n-i:ℕ):ℝ) →
        Remote.Inner betaChi c (2^j) →
        ¬ Labels P ξ (H k) (2^n) (2^j) l L B := by
  obtain ⟨D,U,_,hreg⟩ := transfer hl hδ.le hη hC
  obtain ⟨R,hw,hR,hsep⟩ := scale hB U L
  have hl'₁ : 1 ≤ l := by omega
  have hp := allowance_pos (portion_pos (show 1 ≤ B by omega))
  obtain ⟨D',hcost⟩ := budget hl'₁ hδ ha (by positivity : 0 ≤ 4 / allowance (portion B))
  choose d _hpos hd using fun k =>
    Delay.cutoff R (4 * discount (portion B) (Remote.factor c) ξ (H k) L)
  refine ⟨max D D',d,fun i n hgap hs h => ?_⟩
  have hr := hreg i n (by omega) hs h
  have ht : ∀ᶠ P : Side in atTop, ∀ j ∈ Finset.range (n+1),
      Uniform P (2*value l j) l (2^j) :=
    (eventually_all_finset _).mpr fun j _ => twice hl'₁ (2^j)
  refine ((half_witness hl'₁ (t := 2^n) h.high).and_eventually (ht.and ((eventual_full (2^n)).and
    (Susceptibility.Kernel.tendsto_side.eventually
      (eventually_gt_atTop (2*(4*2^n))))))).mono ?_
  rintro P ⟨hv,ht',hfull,hP⟩
  refine ⟨hv,?_⟩
  intro k j hij hj hg hi hlabels
  have hj' : j ≤ n := by omega
  obtain ⟨hm,hfar⟩ := hd k (2^n) j (one_le_pow₀ one_le_two)
    (by rw [Nat.log_pow (by decide : 1 < 2)]; exact hj)
  have hj₀ : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hK := value_ge hl'₁ j
  have hu' := jump hj₀ hL hl hl' ((Nat.mul_le_mul_right _ hw).trans hm)
    hB hb ((Nat.mul_le_mul_right _ hR).trans hm) hi hc (he _ hj₀) (hH k)
    (by positivity : 0 ≤ 2 * value l j) hξ hu (hsep δ hδ.le n j hr hm)
    hP hfull hlabels (ht' _ (Finset.mem_range.mpr (by omega : j < n+1)))
  exact hv.not_uniform (hu'.mono
    (h.pay hl'₁ hδ.le hij hj' (hcost i n (by omega) h j hj' hg) hfar))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
