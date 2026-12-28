module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Exposure

/-! A pair of ordinary ends outside the record box with a
three-point reading comparable to the product of the axial value
and the charge amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Bridge
open Scaling.Collision (State)

open Scaling.Collision.Fusion (B)
open Scaling.Collision.Fusion.Estimate (far H Apart excess)
open Filter

variable {C δ ρ : ℝ} (p : Level ρ)

private theorem powers {R l : ℝ} (hR : 0 < R) (hl : 0 < l) (Q C P a b : ℝ) :
    Q * (C * (R^ρ * b))^(p.m+1) * (l^(-ρ))^(p.m+1) * (P * a) =
      Q * C^(p.m+1) * P * (a*b) * (R^p.e * b)^p.m * (l^(-p.e))^p.m := by
  have he : (R^ρ)^(p.m+1) = (R^p.e)^p.m := by
    rw [← Real.rpow_mul_natCast hR.le,← Real.rpow_mul_natCast hR.le,p.balance]
  have hf : (l^(-ρ))^(p.m+1) = (l^(-p.e))^p.m := by
    rw [← Real.rpow_mul_natCast hl.le,← Real.rpow_mul_natCast hl.le,
      neg_mul,p.balance,neg_mul]
  rw [mul_pow,mul_pow,mul_pow,he,hf,pow_succ b]
  ring

theorem charges (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ t : ℕ, ∃ D > (0:ℝ), ∀ (β : Band) (j : ℕ), t ≤ j →
      Charge.Regular (B (XY.freeState β)) (-ρ) C (2^j) →
      ∀ (x u v : Site) (Y : Finset Site), Apart (2^j) δ u v Y →
      ((2^j:ℕ):ℝ) ≤ dist x u → ((2^j:ℕ):ℝ) ≤ dist x v →
      Charges p (XY.freeState β) x u v Y (2^j)
        (D * (axial (XY.freeState β) (2^j) * B (XY.freeState β) (2^j)) *
          (((↑(2^j:ℕ):ℝ)^p.e * B (XY.freeState β) (2^j))^p.m)) := by
  obtain ⟨t,ht⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop δ⁻¹).exists
  obtain ⟨Q,hQ,hq⟩ := balanced hρ hh (p.m+1) (2^t)
  obtain ⟨P,hP,hshift⟩ := shift hρ hh hC (t+4)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨t+10,Q * C^(p.m+1) * P,by positivity,fun β j hj' hr x u v Y ha hu hv l hl hl' => ?_⟩
  have hj : t ≤ j := by omega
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
  have he := hq β (j-t) (by omega) v u (insert x Y)
    (by rw [dist_comm]; exact hs.trans ha.gap) (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [dist_comm v,dist_comm u]
        exact ⟨hd.trans hv,hd.trans hu⟩
      exact ⟨hs.trans (ha.gapRight y hy),hs.trans (ha.gapLeft y hy)⟩)
  have hi := he l hl (by rw [← pow_add,Nat.add_sub_of_le hj]; exact hl')
  have hn : axial ν (2^(j-t-4)) ≤ P * axial ν (2^j) := by
    rw [Nat.sub_sub]
    exact hshift β j (by omega) hr
  have hb := (budget_mono ν ρ (Nat.sub_le j t)).trans (budget_regular hr)
  rw [Nat.cast_pow,Nat.cast_two] at hR ⊢
  rw [← powers p hR (by positivity)]
  intro X W h₁ h₂ h₃ h₄
  refine (hi X W h₁ h₂ h₃ h₄).trans ?_
  have hpos := Ratio.Window.budget_pos hν ρ (j-t)
  have hpay := hν.axial_nonneg (2^(j-t-4))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hpos.le hb (p.m+1)) hQ.le) (by positivity)) hn hpay
    (mul_nonneg (mul_nonneg hQ.le (pow_nonneg (hpos.le.trans hb) _)) (by positivity))

theorem first_floor (hC : 0 < C) :
    ∃ d > (0:ℝ), ∀ (β : Band) (j : ℕ),
      Charge.Regular (B (XY.freeState β)) (-ρ) C (2^j) →
      d ≤ (↑(2^j:ℕ):ℝ)^p.e * B (XY.freeState β) (2^j) := by
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  refine ⟨e/C,by positivity,fun β j hr => ?_⟩
  have hν := Active.band β
  rw [div_le_iff₀' hC,Nat.cast_pow,Nat.cast_two]
  have h : e ≤ B (XY.freeState β) 1 := Ratio.floor β.property le_rfl
  refine ((h.trans (budget_floor _ ρ j)).trans (budget_regular hr)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      p.bound) (hν.amplitude_pos _).le) hC.le

theorem witness (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ a > (0:ℝ), ∃ N : ℕ, ∀ (β : Band) (j : ℕ), N ≤ j →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-ρ) C (2^j) →
      ∃ u v : Site, (↑(2^j:ℕ):ℝ) ≤ ‖u‖ ∧ (↑(2^j:ℕ):ℝ) ≤ ‖v‖ ∧
        a * (axial ν (2^j) * B ν (2^j)) ≤ H ν 0 u v := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨p⟩ := level hρ hh
  obtain ⟨δ,b,K,hδ,hb,hK,d,hp⟩ := patch_all hρ hh hC
  obtain ⟨t,P,hP,ht⟩ := charges p hρ hh hC hδ
  obtain ⟨e,he,hl⟩ := first_floor p hC'
  obtain ⟨a,ha,hf⟩ := force p hδ hb hK hP he
  refine ⟨a,ha,max t d,?_⟩
  intro β j hj ν hr
  have hν := Active.band β
  have hR : 0 < (2:ℕ)^j := by positivity
  obtain ⟨U,V,Y,hU,hV,hvol,he⟩ := hp β j ((le_max_right ..).trans hj) hr
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hU))
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hV))
  obtain ⟨hy,hbg⟩ := he u hu v hv
  let x := far (2^j)
  have hu := (Ratio.Mark.outside hy.left).1
  have hv := (Ratio.Mark.outside hy.right).1
  have hx (y : Site) (h : y ∈ Y) : (↑(2^j:ℕ):ℝ) ≤ dist x y :=
    (Ratio.Mark.outside (Critical.Cut.box_subset (show 2^j ≤ 5*2^j/2 by omega) (hy.near h))).1
  have hg := ht β j ((le_max_left ..).trans hj) hr x u v Y hy hu hv
  have hs := hf β _ x u v Y _ _ hR (hν.axial_pos (2^j)) (hν.amplitude_pos _) hy.near
    hvol (hl β j hr) hx hg hbg
  have center (z : Site) (h : (↑(2^j:ℕ):ℝ) ≤ dist x z) :
      (↑(2^j:ℕ):ℝ) ≤ ‖z-x‖ := by rw [← dist_eq_norm,dist_comm]; exact h
  rcases hs with h|⟨y,hy',h⟩
  · refine ⟨u-x,v-x,center _ hu,center _ hv,?_⟩
    rw [H,Return.Label.center hν] at h
    exact h
  · refine ⟨y-x,u-x,center _ (hx y hy'),center _ hu,?_⟩
    rw [H,Return.Label.center hν] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
