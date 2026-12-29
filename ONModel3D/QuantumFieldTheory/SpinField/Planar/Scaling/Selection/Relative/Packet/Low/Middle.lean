module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Volume
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! At energy three halves the absolute row of covariances diverges.
The factorization through a sphere bounds it by the square root of
the same row, up to constants, which is impossible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm partialSum pair)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient shiftMap shiftMap_add shift_preserves)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem not_summable : ¬ Summable (fun i : Site => (1+‖i‖)^(-(3:ℝ))) := by
  intro hs
  have hn (i : Site) : 0 ≤ (1+‖i‖)^(-(3:ℝ)) := Real.rpow_nonneg (by positivity) _
  obtain ⟨V,hV⟩ := summable_iff_vanishing_norm.mp hs 1 one_pos
  obtain ⟨D,hD⟩ := (StatisticalMechanics.eventually_subset_box V).exists
  let T := box (2*D+1) \ box D
  have hd : Disjoint T V := disjoint_of_subset_right hD sdiff_disjoint
  have ht := hV T hd
  rw [Real.norm_of_nonneg (sum_nonneg fun i _ => hn i)] at ht
  refine ht.not_ge ?_
  have hsub : box D ⊆ box (2*D+1) := fun i hi => Critical.mem_box_norm.mpr
    ((Critical.mem_box_norm.mp hi).trans (by exact_mod_cast (show D ≤ 2*D+1 by omega)))
  have hc : ((2*(D:ℝ)+2))^3 ≤ (T.card:ℝ) := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),box_card,box_card]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) D,sq_nonneg (D:ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) D) 3]
  have hp : 0 < 2*(D:ℝ)+2 := by positivity
  have hb : ∀ i ∈ T, ((2*(D:ℝ)+2)^3)⁻¹ ≤ (1+‖i‖)^(-(3:ℝ)) := by
    intro i hi
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 3)
    have h := Critical.mem_box_norm.mp (mem_sdiff.mp hi).1
    push_cast at h
    linarith only [h]
  refine le_trans ?_ (card_nsmul_le_sum T _ _ hb)
  rw [nsmul_eq_mul,← div_eq_mul_inv,one_le_div₀ (by positivity)]
  exact hc

private theorem bounded {a b e t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (ht : 0 ≤ t)
    (h : t ≤ a + b * Real.sqrt (t+e)) : t ≤ (1+a+e+b)^2 := by
  let s := Real.sqrt (t+e)
  have hs : s^2 = t+e := Real.sq_sqrt (add_nonneg ht he)
  have h₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hh : s ≤ 1+a+e+b := by
    by_contra! hn
    have h₁ : 1 ≤ s := by linarith only [hn,ha,hb,he]
    have h₂ : (1+a+e+b)*s < s*s := mul_lt_mul_of_pos_right hn (by linarith only [h₁])
    have h₃ : a+e ≤ (a+e)*s := le_mul_of_one_le_right (add_nonneg ha he) h₁
    change t ≤ a+b*s at h
    nlinarith only [h,h₁,h₂,h₃,hs]
  have h₁ := pow_le_pow_left₀ h₀ hh 2
  linarith only [h₁,hs,he]

theorem Leading.middle (h : Leading v x (3/2) z) (he : Outer v) (hj : Joint Q)
    (a : Observation v (3/2) z) (hz : gradient v.homogeneous v.estimates 0 x = 0) : z = 0 := by
  by_contra hn
  have h₀ : (0:ℝ) ≤ 3/2 := by norm_num
  have hd : (3/2:ℝ) < 3 := by norm_num
  have h₃ : -(2*(3/2:ℝ)) = -3 := by norm_num
  obtain ⟨C,hC,hc⟩ := h.decay h₀ hd he hj a
  obtain ⟨c,hp,hl⟩ := h.positive h₀ hd he hj a hn
  rw [h₃] at hc hl
  obtain ⟨f,hf⟩ := table v x
  obtain ⟨B,hB,hb⟩ := h.screen_decay h₀ hd he hj hf
  let g := fun i => |pair v x x i|
  let b (D : ℕ) := ∑ i ∈ box D, g i
  have hg (i) : 0 ≤ g i := abs_nonneg _
  let V := (eventually_cofinite.mp hl).toFinset
  let E := ∑ i ∈ V, 2 * g i
  have hE : 0 ≤ E := sum_nonneg fun i _ => mul_nonneg zero_le_two (hg i)
  have h₁ (D : ℕ) : b D - E ≤ ∑ i ∈ box D, pair v x x i := by
    have hu : ∑ i ∈ box D, (g i - pair v x x i) ≤ E := by
      rw [← sum_filter_add_sum_filter_not (box D) (fun i => i ∈ V)]
      have hw : ∑ i ∈ (box D).filter (fun i => ¬ i ∈ V), (g i - pair v x x i) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hv := (mem_filter.mp hi).2
        simp only [V,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hv
        exact sub_eq_zero.mpr (abs_of_nonneg ((mul_nonneg hp.le
          (Real.rpow_nonneg (by positivity) _)).trans hv))
      rw [hw,add_zero]
      refine (sum_le_sum fun i _ => (?_ : _ ≤ 2 * g i)).trans
        (sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
          fun i _ _ => mul_nonneg zero_le_two (hg i))
      linarith only [neg_abs_le (pair v x x i),show g i = |pair v x x i| from rfl]
    rw [sum_sub_distrib] at hu
    linarith only [hu,show b D = ∑ i ∈ box D, g i from rfl]
  have h₂ (D : ℕ) : b (2*D) ≤ b D + 64*C := by
    have hsub : box D ⊆ box (2*D) := fun i hi => Critical.mem_box_norm.mpr
      ((Critical.mem_box_norm.mp hi).trans (by exact_mod_cast (show D ≤ 2*D by omega)))
    unfold b
    rw [← sum_sdiff hsub,add_comm]
    refine add_le_add le_rfl ?_
    have hh : ∀ i ∈ box (2*D) \ box D, g i ≤ C*(((D:ℝ)+1)^3)⁻¹ := by
      intro i hi
      refine (hc i).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
      have ho := (mem_sdiff.mp hi).2
      rw [Critical.mem_box_norm,not_le] at ho
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith only [ho]) 3)
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [nsmul_eq_mul]
    have hq : ((box (2*D) \ box D).card:ℝ) ≤ 64*((D:ℝ)+1)^3 := by
      refine (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ((box_size (2*D)).trans ?_)
      push_cast
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (show 2*(D:ℝ)+1 ≤ 2*((D:ℝ)+1) by linarith) 3) (by norm_num)).trans_eq ?_
      ring
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq ?_
    field_simp
  let R := (1+(E+1)+64*C+B*Real.sqrt 8)^2
  have h₄ : ∀ᶠ D in atTop, b D ≤ R := by
    filter_upwards [hb,(balance hj hz hf).eventually (gt_mem_nhds one_pos)] with D hD hu
    rw [region_pair] at hu
    refine bounded (add_nonneg hE zero_le_one) (by positivity) (by positivity)
      (sum_nonneg fun i _ => hg i) ?_
    have hq : ((D:ℝ)+1)^(-(3/2:ℝ)) * Real.sqrt (((D:ℝ)+1)^3) = 1 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      norm_num
    have hr : ‖lift v (region v.fixed v.homogeneous x D).val‖ ≤
        Real.sqrt (((D:ℝ)+1)^3) * (Real.sqrt 8 * Real.sqrt (b D + 64*C)) := by
      rw [← Real.sqrt_mul (by norm_num),← Real.sqrt_mul (by positivity)]
      refine (lift_norm v _).trans (Real.le_sqrt_of_sq_le ((region_norm v x D).trans ?_))
      refine (mul_le_mul_of_nonneg_left (h₂ D) (by positivity)).trans_eq ?_
      ring
    have hs := (abs_real_inner_le_norm (screen (v := v) hj f D)
      (lift v (region v.fixed v.homogeneous x D).val)).trans
        (mul_le_mul hD hr (norm_nonneg _) (by positivity))
    have hw : B*((D:ℝ)+1)^(-(3/2:ℝ)) *
        (Real.sqrt (((D:ℝ)+1)^3) * (Real.sqrt 8 * Real.sqrt (b D + 64*C))) =
        B * Real.sqrt 8 * Real.sqrt (b D + 64*C) := by
      calc
        _ = (((D:ℝ)+1)^(-(3/2:ℝ)) * Real.sqrt (((D:ℝ)+1)^3)) *
          (B * Real.sqrt 8 * Real.sqrt (b D + 64*C)) := by ring
        _ = _ := by rw [hq,one_mul]
    rw [hw] at hs
    linarith only [h₁ D,hu,hs,le_abs_self ⟪screen (v := v) hj f D,
      lift v (region v.fixed v.homogeneous x D).val⟫]
  have hs : Summable g := by
    refine summable_of_sum_le hg (c := R) fun W => ?_
    obtain ⟨D,hD,hW⟩ := (h₄.and (StatisticalMechanics.eventually_subset_box W)).exists
    exact (sum_le_sum_of_subset_of_nonneg hW fun i _ _ => hg i).trans hD
  refine not_summable ((hs.mul_left c⁻¹).of_norm_bounded_eventually ?_)
  filter_upwards [hl] with i hi
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← div_eq_inv_mul,
    le_div_iff₀' hp]
  exact hi.trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
