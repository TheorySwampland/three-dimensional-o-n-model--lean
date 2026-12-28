module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Axis

/-! Uniform price for one distinguished and seven moving marks. The
near cutoff is a fixed fraction of the box. The charge record controls all
eight costs without a growth hypothesis on the ordinary susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark

open Filter NonGaussian NearLeg Bridge
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H Apart)
open StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)
open NearLeg.Mirror (tip)

variable {ν : State} {C δ Z : ℝ} {j k t : ℕ} {a b x : Site} {S : Finset Site}

private theorem ends (hν : Active ν) (hZ : 1 ≤ Z) (h : ∀ i, Control ν slope i Z)
    (hab : (2:ℝ)^k ≤ dist a b)
    (hs : ∀ y ∈ S, (2:ℝ)^k ≤ dist a y ∧ (2:ℝ)^k ≤ dist b y) :
    Window.Ends ν slope k a b S ((factor + Z * slidingConstant) * A ν (2^k)) := by
  have hz := zero_lt_one.trans_le hZ
  have hx := hν.A_pos (by positivity : 0 < (2:ℕ)^k)
  have hf := factor_pos
  have hc := slidingConstant_pos
  have hp : 0 < (2:ℝ)^k := by positivity
  have hj {j : ℕ} (hj : 64*2^j ≤ 2^k) : 64*(2:ℝ)^j ≤ 2^k := by exact_mod_cast hj
  have aux {y : Site} (hy : (2:ℝ)^k ≤ 8 * dist b y) :
      twoPoint ν (b-y) ≤ (factor + Z * slidingConstant) * A ν (2^k) := by
    exact (Window.point_near hν (by positivity : 0 < (2:ℕ)^k)
      (by rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_two]; exact hy)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx.le)
  have hu := aux (y := a) (by rw [dist_comm]; linarith only [hp,hab])
  refine ⟨by positivity,dist_pos.mp (hp.trans_le hab),
    fun y hy => by linarith only [hp,(hs y hy).1],
    fun y hy => by linarith only [hp,(hs y hy).2],
    hu,fun y hy => aux (by linarith only [hp,(hs y hy).2]),?_,?_⟩
  · rintro i hi z (rfl|⟨y,hy,hz⟩)
    · exact hu
    apply aux
    have h₁ := dist_triangle b z y
    have h₂ := hz.dist_le
    rw [Nat.cast_pow,Nat.cast_two] at h₂
    linarith only [hp,(hs y hy).2,hj hi,h₁,h₂]
  · intro i hi y hy s
    have hd : ((2^k:ℕ):ℝ) ≤ ‖b-y‖ := by
      rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_two]
      exact (hs y hy).2
    have hw := hν.width_pos slope i
    rw [fourPoint_comm_right,Return.Label.center hν]
    have hv : (2:ℝ)^i ≤ ‖tip (2^i) s y-y‖ := by
      rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two]
    refine (h i _ _ hv (by rw [← dist_eq_norm]; linarith only [hp,(hs y hy).2,hj hi])).trans ?_
    rw [mul_comm (width _ _ _)]
    apply mul_le_mul_of_nonneg_right _ hw.le
    refine (mul_le_mul_of_nonneg_left
      (Return.Triple.outer_density hν (by positivity) hd) hz.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hf.le) hx.le

theorem density_shift (hν : Active ν) (ht : t ≤ j) :
    A ν (2^(j-t)) ≤ ((2:ℝ)^t)^3 * A ν (2^j) := by
  have h := Critical.susceptibility_mono hν.regular.nonneg
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le j t))
  have hm : boxSum ν (2^(j-t)) ≤ boxSum ν (2^j) := h
  rw [A,A,Nat.cast_pow,Nat.cast_pow,Nat.cast_two,← mul_div_assoc]
  rw [show (2:ℝ)^j = (2:ℝ)^t * 2^(j-t) by rw [← pow_add,Nat.add_sub_of_le ht],mul_pow]
  rw [mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right hm (by positivity)

private theorem powers {R l : ℝ} (hR : 0 < R) (hl : 0 < l) (Q C P a b : ℝ) :
    Q * (C * (R^slope * b))^8 * (l^(-slope))^8 * (P * a) =
      Q * C^8 * P * (a*b) * (R^exponent * b)^7 * (l^(-exponent))^7 := by
  have he : (R^slope)^8 = (R^exponent)^7 := by
    rw [← Real.rpow_mul_natCast hR.le,← Real.rpow_mul_natCast hR.le]
    norm_num [exponent,slope]
  have hf : (l^(-slope))^8 = (l^(-exponent))^7 := by
    rw [← Real.rpow_mul_natCast hl.le,← Real.rpow_mul_natCast hl.le]
    norm_num [exponent,slope]
  rw [mul_pow,mul_pow,mul_pow,he,hf]
  ring

theorem charges (hC : 0 < C) (hδ : 0 < δ) :
    ∃ t : ℕ, ∃ D > (0:ℝ), ∀ (β : Band) (j : ℕ), t ≤ j →
      Charge.Regular (B (XY.freeState β)) (-slope) C (2^j) →
      ∀ (x u v : Site) (Y : Finset Site), Apart (2^j) δ u v Y →
      ((2^j:ℕ):ℝ) ≤ dist x u → ((2^j:ℕ):ℝ) ≤ dist x v →
      Charges (XY.freeState β) x u v Y (2^j)
        (D * (A (XY.freeState β) (2^j) * B (XY.freeState β) (2^j)) *
          (((↑(2^j:ℕ):ℝ)^exponent * B (XY.freeState β) (2^j))^7)) := by
  obtain ⟨t,ht⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop δ⁻¹).exists
  obtain ⟨Z,hZ,hz⟩ := Window.uniform slope_pos.le slope_lt
  obtain ⟨Q,hQ,hq⟩ := Window.separated_charge slope_pos.le 8 (2^t)
  let P := (factor + Z * slidingConstant) * ((2:ℝ)^t)^3
  have hP : 0 < P := by
    have hf := factor_pos
    have hc := slidingConstant_pos
    have hu := zero_lt_one.trans_le hZ
    unfold P
    positivity
  refine ⟨t,Q * C^8 * P,by positivity,fun β j hj hr x u v Y ha hu hv l hl hl' => ?_⟩
  let ν := XY.freeState (β:ℝ)
  have hν := Active.band β
  have hR : 0 < (↑(2^j:ℕ):ℝ) := by positivity
  have hs : (2:ℝ)^(j-t) ≤ δ * ((2^j:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two,
      show (2:ℝ)^j = 2^t * 2^(j-t) by rw [← pow_add,Nat.add_sub_of_le hj],
      ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
      (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hδ).mp ht)
  have hd : (2:ℝ)^(j-t) ≤ ((2^j:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two]
    exact pow_le_pow_right₀ one_le_two (Nat.sub_le j t)
  have he := ends hν hZ (hz β) (a := v) (b := u) (k := j-t) (S := insert x Y)
    (by rw [dist_comm]; exact hs.trans ha.gap) (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [dist_comm v,dist_comm u]
        exact ⟨hd.trans hv,hd.trans hu⟩
      exact ⟨hs.trans (ha.gapRight y hy),hs.trans (ha.gapLeft y hy)⟩)
  have hi := hq β he l hl (by rw [← pow_add,Nat.add_sub_of_le hj]; exact hl')
  have hn : (factor + Z * slidingConstant) * A ν (2^(j-t)) ≤ P * A ν (2^j) := by
    have hf := factor_pos
    have hc := slidingConstant_pos
    have hu' := zero_lt_one.trans_le hZ
    unfold P
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (density_shift hν hj) (by positivity)
  have hb := (budget_mono ν slope (Nat.sub_le j t)).trans (budget_regular hr)
  rw [Nat.cast_pow,Nat.cast_two] at hR ⊢
  rw [← powers hR (by positivity)]
  refine (hi.mono ?_).2
  have hpos := Window.budget_pos hν slope (j-t)
  have hpay := he.pay
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hpos.le hb 8) hQ.le) (by positivity)) hn hpay (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark
