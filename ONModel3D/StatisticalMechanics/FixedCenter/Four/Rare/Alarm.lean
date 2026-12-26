module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Definition
import Mathlib.Tactic

/-! A small center in each plane is sufficient for the joint four-dimensional
ball. If no threshold is crossed, the edge is kept with probability one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare

open MeasureTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {β Δ b C K R d : ℝ}
  {ω : World N V E m} {e : E}

theorem center_nonneg (C : ℝ) (e : E) (p : Bool) (ω : World N V E m) : 0 ≤ center C e p ω :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem path_nonneg (R : ℝ) (i : Index E) (ω : World N V E m) : 0 ≤ path R i ω :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem count_nonneg (K : ℝ) (n : Flow (Side E)) (i : Side E) : 0 ≤ count K n i := by
  unfold count
  split <;> norm_num

theorem alarm_nonneg (C R : ℝ) (e : E) (ω : World N V E m) : 0 ≤ alarm C R e ω :=
  add_nonneg (sum_nonneg fun _ _ => center_nonneg _ _ _ _)
    (sum_nonneg fun _ _ => path_nonneg _ _ _)

theorem center_lt (h : alarm C R e ω < 1) (p : Bool) : ‖ω.1.2 (e,p)‖ < C/2 := by
  by_contra! hh
  have hu : center C e p ω ≤ alarm C R e ω :=
    (single_le_sum (f := fun q => center C e q ω) (fun _ _ => center_nonneg _ _ _ _)
      (mem_univ p)).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => path_nonneg _ _ _))
  rw [center,Set.indicator_of_mem hh] at hu
  exact h.not_ge hu

theorem path_lt (h : alarm C R e ω < 1) (i : Index E) (hi : i.1.1.1 = e) :
    Mesh.maximum ω.2 i < R/2 := by
  by_contra! hh
  have hm : i ∈ Fill.indices {e} := (Fill.mem_indices _).mpr (mem_singleton.mpr hi)
  have hu : path R i ω ≤ alarm C R e ω :=
    (single_le_sum (f := fun l => path R l ω) (fun _ _ => path_nonneg _ _ _)
      hm).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => center_nonneg _ _ _ _))
  rw [path,Set.indicator_of_mem hh] at hu
  exact h.not_ge hu

theorem inBall (h : alarm C R e ω < 1) : Fill.InBall C ω.1.2 e := by
  unfold Fill.InBall
  have hu (p : Bool) := pow_le_pow_left₀ (norm_nonneg _) (center_lt h p).le 2
  linarith only [hu true, hu false, sq_nonneg C]

theorem keep_le (hC : 0 ≤ C) (hR : 0 < R) (K : ℝ) (e : E)
    (ω : World N V E m) (n : Flow (Side E)) :
    1 - Label.keep C K R n ω e ≤ alarm C R e ω + ∑ p : Bool, count K n (e,p) := by
  by_cases hu : 1 ≤ alarm C R e ω + ∑ p : Bool, count K n (e,p)
  · exact (sub_le_self _ (Label.keep_nonneg _ _ _ _ _ _)).trans hu
  have hp := alarm_nonneg C R e ω
  have hq : 0 ≤ ∑ p : Bool, count K n (e,p) := sum_nonneg fun _ _ => count_nonneg _ _ _
  have ha : alarm C R e ω < 1 := (le_add_of_nonneg_right hq).trans_lt (lt_of_not_ge hu)
  have hb (p : Bool) : (Arrow.total n (e,p) : ℝ) ≤ K := by
    by_contra! hh
    have hc : count K n (e,p) ≤ ∑ q : Bool, count K n (e,q) :=
      single_le_sum (f := fun q => count K n (e,q)) (fun _ _ => count_nonneg _ _ _) (mem_univ p)
    rw [count,ite_eq_left hh] at hc
    exact hu (hc.trans (le_add_of_nonneg_left hp))
  have he : Label.Eligible C K n ω.1 e :=
    ⟨⟨fun p => (center_lt ha p).le.trans (half_le_self hC), inBall ha⟩,hb⟩
  rw [Label.keep_one hR he (fun i hi => (path_lt ha i hi).le),sub_self]
  exact add_nonneg hp hq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end
