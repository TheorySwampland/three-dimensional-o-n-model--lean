module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Limit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The limit kernel of summable/laplacian.md is homogeneous of degree `-5`: a
dilation moves the ends of the scales, which telescopes in the index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open Radial (rad)
open scoped Topology

variable {D : Site → ℝ} {P : ℕ → ℕ → ℝ} {U : Ultrafilter ℕ} {a : ℝ} {x : Point 2}

/-- The part of a ray between a dyadic scale and its dilation. -/
def arc (D : Site → ℝ) (x : Point 2) (a : ℝ) (i : ℕ) : ℝ :=
  ∫ t in (2:ℝ)^i..2^i*a, t^4 * D (ray x t)

theorem Decaying.arc_size (h : Decaying D) (ha : 0 < a) (hx : x ≠ 0) :
    ∃ (l : ℕ) (C : ℝ), ∀ i, |arc D x a i| ≤ C * energy D (i-l) := by
  obtain ⟨c,hc,k,hk⟩ := exists_coord hx
  have hb : 0 < min 1 a := lt_min one_pos ha
  obtain ⟨l,hl⟩ := radius_lower (mul_pos hb hc) zero_le_one
  obtain ⟨C,hC,hp⟩ := h.point l
  refine ⟨l, max 1 a ^ 4 * |a-1| * C, fun i => ?_⟩
  have h2 : (0:ℝ) < 2^i := by positivity
  have hE := (h.regular.pos (i-l)).le
  have key t (ht : min 1 a * 2^i ≤ t) : (32:ℝ)^i * |D (ray x t)| ≤ C * energy D (i-l) := by
    refine hp i _ fun hi => ?_
    have ht0 : 0 < t := (mul_pos hb h2).trans_le ht
    have hs k : |(ray x t k : ℝ) - t / min 1 a * (min 1 a • x) k| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
      exact (near_ray x).close t ht0 k
    refine (Nat.le_add_right _ _).trans (hl i (t / min 1 a) 0 (min 1 a • x) (min 1 a • x)
      (ray x t) (ray x t) ?_ (by positivity) ⟨k,?_⟩ (by simp) hs hs hi)
    · rwa [le_div_iff₀ hb, mul_comm]
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hb]
      gcongr
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2:ℝ)^i) (b := 2^i*a)
    (f := fun t => t^4 * D (ray x t))
    (C := max 1 a ^ 4 * (C * energy D (i-l)) / 2^i) fun t ht => ?_
  · refine hbd.trans (le_of_eq ?_)
    rw [show (2:ℝ)^i*a - 2^i = 2^i * (a-1) by ring, abs_mul, abs_of_pos h2]
    field_simp
  · obtain ⟨h3,h4⟩ := Set.mem_uIoc.1 ht |>.elim
      (fun h => (⟨(mul_le_of_le_one_left h2.le (min_le_left _ _)).trans h.1.le,
        h.2.trans (by rw [mul_comm]; gcongr; exact le_max_right _ _)⟩ :
          min 1 a * 2^i ≤ t ∧ t ≤ max 1 a * 2^i))
      (fun h => ⟨le_trans (by rw [mul_comm]; gcongr; exact min_le_right _ _) h.1.le,
        h.2.trans (le_mul_of_one_le_left h2.le (le_max_left _ _))⟩)
    have ht0 : 0 < t := (mul_pos hb h2).trans_le h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < t^4 by positivity), le_div_iff₀ h2]
    calc t^4 * |D (ray x t)| * 2^i ≤ (max 1 a * 2^i)^4 * |D (ray x t)| * 2^i := by gcongr
      _ = max 1 a ^ 4 * (32^i * |D (ray x t)|) := by
        rw [show (32:ℝ)^i = (2^i)^5 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (key t h3) (by positivity)

theorem Decaying.layer_scale (h : Decaying D) (ha : 0 < a) (i : ℕ) :
    a^5 * layer D (ray (a • x)) i - layer D (ray x) i = arc D x a (i+1) - arc D x a i := by
  have hi := h.integrable (near_ray x).measurable
  have h1 : a^5 * layer D (ray (a • x)) i =
      ∫ t in (2:ℝ)^i*a..2^(i+1)*a, t^4 * D (ray x t) := by
    have h2 := intervalIntegral.integral_comp_mul_right (a := (2:ℝ)^i) (b := 2^(i+1))
      (fun t => t^4 * D (ray x t)) ha.ne'
    have h3 : (fun t => (t*a)^4 * D (ray x (t*a))) =
        fun t => a^4 * (t^4 * D (ray (a • x) t)) := by
      funext t
      have : ray x (t*a) = ray (a • x) t := by
        funext k; simp only [ray, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [this]; ring
    rw [h3, intervalIntegral.integral_const_mul, smul_eq_mul] at h2
    calc a^5 * layer D (ray (a • x)) i = a * (a^4 * layer D (ray (a • x)) i) := by ring
      _ = _ := by rw [layer, h2, mul_inv_cancel_left₀ ha.ne']
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi ((2:ℝ)^i) (2^i*a)) (hi (2^i*a) (2^(i+1)*a))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hi ((2:ℝ)^i) (2^(i+1))) (hi (2^(i+1)) (2^(i+1)*a))
  rw [h1]
  unfold layer arc
  linarith

theorem blow_scale (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : 0 < a) (hx : x ≠ 0) : blow D P U (a • x) = blow D P U x / a^5 := by
  have hx' : a • x ≠ 0 := smul_ne_zero ha.ne' hx
  obtain ⟨l,C,hC⟩ := h.arc_size ha hx
  have h1 := (hP.shift h.regular hC).mono_left hU
  have h2 := ((tendsto_blend h hP hU hx').const_mul (a^5)).sub (tendsto_blend h hP hU hx)
  obtain ⟨M,hM⟩ := h.layer_bounded hx' (near_ray _)
  obtain ⟨B,hB⟩ := h.layer_bounded hx (near_ray x)
  have h3 : a^5 * blow D P U (a • x) - blow D P U x = 0 := by
    refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
    simp only [← h.layer_scale ha]
    rw [hP.ratio_sub n (C := a^5 * M) (fun i => ?_) hB, ratio_mul_left, blend, blend]
    rw [abs_mul, abs_of_pos (show 0 < a^5 by positivity)]
    gcongr
    exact hM i
  rw [eq_div_iff (by positivity)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
