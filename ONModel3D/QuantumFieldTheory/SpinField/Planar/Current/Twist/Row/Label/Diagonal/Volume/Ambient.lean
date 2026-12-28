module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Price
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! At a separated pair the ambient bound is unconditional on
the finite graph. The order-five estimate is taken before any
comparison with the graph in which exterior edges are removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter XY NonGaussian NearLeg
open Scaling.Collision.Fusion (A B)
open Scaling.Thermal.Length.Ratio
open Arrival (place)

private theorem enough {j : ℕ} (hj : 2 ≤ j) :
    (↑(2^j:ℕ):ℝ)^3 ≤ 64 * ((box (2^j/4)).card:ℝ) := by
  have ht : (2:ℕ)^j = 4 * (2:ℕ)^(j-2) := by
    rw [show 4 = (2:ℕ)^2 by decide, ← pow_add, Nat.add_sub_of_le hj]
  rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 4), Nat.cast_mul, mul_pow]
  rw [show ((4:ℕ):ℝ)^3 = 64 by norm_num]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Critical.cube_le_card_box (2^(j-2)))
    (by norm_num)

private theorem normalize {s n g b w C Q F L : ℝ} (hc : 0 < C) (hq : 0 < Q)
    (hl : 0 < L) (hs : 0 < s) (hn : 0 ≤ n) (hg : 0 < g) (hw : 0 < w)
    (hv : s^3 ≤ 64 * n) (hu : w ≤ F*b) :
    L * (Q * (s^3*w))^2 * (C * g) ≤ L * (Q * 64 * F)^2 * C * n^2 * g * b^2 := by
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul hv hu hw.le (by positivity)) hq.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) hl.le) (mul_pos hc hg).le).trans_eq (by ring)

theorem ambient {δ F : ℝ} (hδ : 0 < δ) (hF : 1 ≤ F) :
    ∃ J : ℕ, ∃ C > (0:ℝ), ∀ (β : Band) (j : ℕ), J ≤ j →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      Charge.Regular (B ν) (-Mark.slope) F s → Ambient β s (box (s/4)) δ C := by
  obtain ⟨d,Q,C,hQ,hC,hp⟩ := prices hδ
  obtain ⟨L,K,hk⟩ := exists_scale (ρ := Mark.slope) (m := 5) (by norm_num [Mark.slope])
  let M := 1 + K * (L:ℝ)^((3-Mark.slope)*(↑(5:ℕ):ℝ))
  let T := Q^(1/(↑(5:ℕ):ℝ))
  have hM : 0 < M := by
    have h := hk.pos
    unfold M
    positivity
  have hT : 0 < T := by unfold T; positivity
  have hF' := zero_lt_one.trans_le hF
  refine ⟨max d 2, M * (T * 64 * F)^2 * C, by positivity, ?_⟩
  intro β j hj ν s hr u hu v hv huv
  have hs : 0 < s := by unfold s; positivity
  have hn := Return.Active.band β
  have hb := in_band β.property
  obtain ⟨hpay,hcharge⟩ := hp β j ((le_max_left ..).trans hj)
  obtain ⟨hg,hd⟩ := hcharge (box (s/4)) (Finset.Subset.refl _) u hu v hv huv
  have hA := hn.A_pos hs
  have hw := hn.width_pos Mark.slope j
  have hS := Critical.Cut.box_subset (show s/4 ≤ s by omega)
  filter_upwards [StatisticalMechanics.eventually_subset_box (box (8*s))] with N hN
  have he (x) (hx : x ∈ box (s/4)) : (place N 0 x).val = x :=
    place_zero (hN (Critical.Cut.box_subset (show s/4 ≤ 8*s by omega) hx))
  have ha := place_zero (hN (Finset.mem_sdiff.mp hu).1)
  have hb' := place_zero (hN (Finset.mem_sdiff.mp hv).1)
  refine (finite_second hb.1.le hk (place N 0 u) (place N 0 v) (place N 0) he hs hS
    (by decide) (by decide) (mul_pos hC hA) hw hQ hpay
    (by rw [ha,hb']; exact hg) (by rw [ha,hb']; exact hd)).trans ?_
  exact normalize hC hT hM (Nat.cast_pos.mpr hs) (Nat.cast_nonneg _) hA hw
    (enough ((le_max_right ..).trans hj)) (Mark.width_same hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
