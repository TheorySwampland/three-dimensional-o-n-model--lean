module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Unit

/-! Square sum per diameter class, including the cost of expanding large cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {T D : Finset ι} {d : ι → ℕ}
  {R b q ρ : ℝ} {r n : ℕ}

theorem amount_volume (hR : 0 < R) (hb : 0 < b) (hq : 1 ≤ q) (hρ : ρ ≤ 1.0001) (hr : 2 ≤ r) :
    amount n r R (R/q) b ρ ^ 2 * (R/q)^(3*r) * (16 * q^(1/4:ℝ))^r ≤
      ((n:ℝ)^(3054*r))^2 * 16^r * (q^(-(1/2):ℝ))^2 := by
  have hu : 0 < R^3*b^2 := by positivity
  rw [amount,div_pow,mul_pow,← pow_mul (√_),mul_comm r 2,pow_mul (√_),Real.sq_sqrt hu.le,
    div_mul_eq_mul_div, div_mul_eq_mul_div,div_le_iff₀ (pow_pos hu _)]
  have he := mul_le_mul_of_nonneg_left (dyadic_power (b := b) hR hq hρ hr)
    (sq_nonneg ((n:ℝ)^(3054*r)))
  linarith only [he]

theorem cost_power (hn : 72 ≤ (n:ℝ)) (r : ℕ) :
    ((2:ℝ)^r)^2 * (n:ℝ)^(214*r) * (((n:ℝ)^(3054*r))^2 * 16^r) ≤
      ((n:ℝ)^(3162*r))^2 := by
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  calc _ = (64:ℝ)^r * (n:ℝ)^(6322*r) := by
        rw [show 64 = (2:ℝ)^2 * 16 by norm_num,mul_pow,
          ← pow_mul 2,← pow_mul 2,mul_comm r 2,← pow_mul,
          show 6322*r = 214*r + 3054*r*2 by ring,pow_add]
        ring
    _ ≤ (n:ℝ)^r * (n:ℝ)^(6322*r) := by gcongr; linarith
    _ ≤ _ := by
        rw [← pow_add,← pow_mul]
        exact pow_le_pow_right₀ hn₁ (by omega)

def allot (n r : ℕ) (q R : ℝ) (D : Finset ι) (d : ι → ℕ) : ℝ :=
  (n:ℝ)^(3162*r) * rate D R d (1/32000000) * q^(-(1/2):ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem allot_nonneg (hR : 0 ≤ R) (hq : 0 ≤ q) : 0 ≤ allot n r q R D d := by
  have hr := rate_nonneg (D := D) (d := d) (θ := 1/32000000) hR
  unfold allot
  positivity

theorem cost_le (hn : 72 ≤ (n:ℝ)) (hR : 0 < R) (hb : 0 < b) (hq : 1 ≤ q)
    (hρ : ρ ≤ 1.0001) (hr : 2 ≤ Fintype.card ι) (ht : T ⊆ D) (hd : ∀ i ∈ D, 1 ≤ d i)
    (hw : ∀ i ∈ D \ T, R/q ≤ 16 * d i) :
    ((2:ℝ)^Fintype.card ι)^2 * ((n:ℝ)^(214*Fintype.card ι) *
      amount n (Fintype.card ι) R (R/q) b ρ ^ 2 * (R/q)^(3*Fintype.card ι) *
        rate T (R/q) d (1/16000000)) ≤ allot n (Fintype.card ι) q R D d ^ 2 := by
  have hg := rate_scale hR hq (by norm_num : (0:ℝ) ≤ 1/16000000) (by norm_num) ht hd hw
  have hv := amount_volume (n := n) hR hb hq hρ hr
  have hs : rate D R d (1/32000000)^2 = rate D R d (1/16000000) := by
    rw [← Real.rpow_natCast _ 2, rate_rpow hR hd]
    norm_num
  have hz := rate_nonneg (D := D) (d := d) (θ := 1/16000000) hR.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity))
    (by positivity)).trans ?_
  rw [allot,mul_pow _ (q^(-(1/2):ℝ)),mul_pow _ (rate _ _ _ _),hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_power hn (Fintype.card ι)) hz) (sq_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((2:ℝ)^Fintype.card ι)^2 *
    (n:ℝ)^(214*Fintype.card ι) * rate D R d (1/16000000))
  linarith only [h₁]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
