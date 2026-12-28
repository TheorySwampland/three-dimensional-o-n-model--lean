module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Patch

/-! The marked exchange produces two ordinary endpoints outside the
box. Both may depend on the temperature and the radius, while the
normalizing constant is common to the entire window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark

open StatisticalMechanics.PhaseDiagram NonGaussian NearLeg
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H far)
open Return (Active)

variable {C c D : ℝ}

theorem first_floor (hC : 0 < C) :
    ∃ d > (0:ℝ), ∀ (β : Band) (j : ℕ),
      Charge.Regular (B (XY.freeState β)) (-slope) C (2^j) →
      d ≤ (↑(2^j:ℕ):ℝ)^exponent * B (XY.freeState β) (2^j) := by
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  refine ⟨e/C,by positivity,fun β j hr => ?_⟩
  have hν := Active.band β
  rw [div_le_iff₀' hC,Nat.cast_pow,Nat.cast_two]
  have h : e ≤ B (XY.freeState β) 1 := Ratio.floor β.property le_rfl
  refine ((h.trans (budget_floor _ slope j)).trans (budget_regular hr)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (by norm_num [exponent,slope])) (hν.amplitude_pos _).le) hC.le

private theorem widen (hC : 1 ≤ C) (β : Band) {j : ℕ}
    (hr : Charge.Regular (B (XY.freeState β)) (-(2:ℝ)) C (2^j)) :
    Charge.Regular (B (XY.freeState β)) (-slope) C (2^j) := by
  intro r h₁ h₂
  have hp : 0 < (↑(2^j:ℕ):ℝ) := by positivity
  have hq : 0 < (r:ℝ) := Nat.cast_pos.mpr h₁
  exact (hr _ h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (div_pos hq hp) ((div_le_one hp).mpr (Nat.cast_le.mpr h₂)) (neg_le_neg slope_gt.le))
      (zero_le_one.trans hC)) ((Active.band β).amplitude_pos _).le)

theorem witness (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) :
    ∃ a > (0:ℝ), ∃ N : ℕ, ∀ (β : Band) (j : ℕ), N ≤ j → (2:ℝ)^j * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-(2:ℝ)) C (2^j) →
      ∃ u v : Site, (↑(2^j:ℕ):ℝ) ≤ ‖u‖ ∧ (↑(2^j:ℕ):ℝ) ≤ ‖v‖ ∧
        a * (A ν (2^j) * B ν (2^j)) ≤ H ν 0 u v := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨δ,b,K,hδ,hb,hK,d,hp⟩ := patch_all hC hc hd
  obtain ⟨t,P,hP,ht⟩ := charges hC' hδ
  obtain ⟨e,he,hl⟩ := first_floor hC'
  obtain ⟨a,ha,hf⟩ := force hδ hb hK hP he
  refine ⟨a,ha,max t d,?_⟩
  intro β j hj hw ν hreg
  have hr := widen hC β hreg
  have hν := Active.band β
  have hR : 0 < (2:ℕ)^j := by positivity
  obtain ⟨U,V,Y,hU,hV,hvol,he⟩ := hp β j ((le_max_right ..).trans hj) hw hr
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hU))
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hV))
  obtain ⟨hy,hbg⟩ := he u hu v hv
  let x := far (2^j)
  have hu := (outside hy.left).1
  have hv := (outside hy.right).1
  have hx (y : Site) (h : y ∈ Y) : (↑(2^j:ℕ):ℝ) ≤ dist x y :=
    (outside (Critical.Cut.box_subset (show 2^j ≤ 5*2^j/2 by omega) (hy.near h))).1
  have hg := ht β j ((le_max_left ..).trans hj) hr x u v Y hy hu hv
  have hs := hf β _ x u v Y _ _ hR (hν.A_pos hR) (hν.amplitude_pos _) hy.near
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark
