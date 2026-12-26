module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Remainder
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Interval

/-! Integrating the derivative along the entire interpolation segment.
Near its two ends we retain the crude bound proportional to volume, so
a discarded interval of length t² costs only t² per vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset MeasureTheory
open Transport (point point_mem)
open Coordinate (clip)
open Angular (visits)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D b h s : ℝ} {d : V → ℝ} {z : (V → ℝ) × (V → ℝ)}
local notation "P" => ((V → ℝ) × (V → ℝ))
local notation "U" => Set.Icc (0:ℝ) 1

omit [Fintype V] [DecidableEq V] in
theorem continuous_point_time (z : P) : Continuous fun s => point s z := by
  unfold point
  fun_prop

theorem continuous_via_time (hn : Network u v J D) (t : E → ℝ) (b : ℝ) (d : V → ℝ) (h : ℝ)
    (c : ℝ → ℝ) (z : P) : Continuous (fun s => via u v J t b d h c s z) := by
  refine continuous_finsetSum _ fun i _ =>
    ((continuous_G hn t b d (bad h z) i).comp (continuous_point_time z)).mul ?_
  exact ((Coordinate.continuous_clip b (d i)).comp
    ((continuous_apply i).comp (continuous_point_time z))).mul continuous_const

theorem continuous_drop_time (hn : Network u v J D) (t : E → ℝ) (d : V → ℝ)
    (B : Finset V) (z : P) : Continuous (fun s => drop u v J t d B s z) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_grad hn t d B i).comp (continuous_point_time z)).mul continuous_const

theorem decrease (hn : Network u v J D) (t : E → ℝ) (B : Finset V)
    (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    A u v J t d B (point a z) - A u v J t d B (point b z) =
      ∫ s in Set.Icc a b, drop u v J t d B s z := by
  have hr : Slope.Regular (fun s => -A u v J t d B (point s z))
      (fun s => drop u v J t d B s z) := by
    refine ⟨(continuous_drop_time hn t d B z).continuousOn, fun s hs => ?_⟩
    have hx (i : V) : HasDerivWithinAt (fun r => point r z i) (z.2 i - z.1 i) U s := by
      simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine HasDerivAt.hasDerivWithinAt ?_
      exact ((((hasDerivAt_id' s).const_sub 1).mul_const (z.1 i)).add
        ((hasDerivAt_id' s).mul_const (z.2 i))).congr_deriv (by ring)
    have he := deriv_path hn t B (x := fun r => point r z) (x' := fun i => z.2 i - z.1 i)
      hs (fun _ hs' => point_mem hz hs') hx
    refine he.neg.congr_deriv ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hr.integral ha hb hab, neg_sub_neg]

theorem drop_endpoint (hn : Network u v J D) (hd : Split.Box d) (ht : ∀ e, |t e| ≤ 1 / 2)
    (h : ℝ) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1) (hs : s ∈ U) :
    drop u v J t d (bad h z) s z ≤ endpoint D * Fintype.card V := by
  have hw := point_mem hz hs
  have hm := raised_mem (bad h z) hw
  refine le_trans ?_ (visits_sum_le hn ht (w := raised (bad h z) d (point s z))
    ⟨hm.1, hm.2.trans hd.small⟩)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ bad h z
  · exact (mul_nonpos_of_nonpos_of_nonneg (grad_on hn hd t hw hi).2
      (sub_nonneg.mpr (ho i))).trans (Angular.visits_nonneg hn t hm.1 i)
  rw [visits, mul_comm (raised _ _ _ _), raised_of_notMem hi]
  exact mul_le_mul (grad_le hn t _ hw i) (delta_le_point ho hs hi)
    (sub_nonneg.mpr (ho i)) (Angular.slope_nonneg hn t hm.1 i)

theorem endpoint_decrease (hn : Network u v J D) (hd : Split.Box d) (ht : ∀ e, |t e| ≤ 1 / 2)
    (h : ℝ) (hz : z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : z.2 ≤ z.1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    A u v J t d (bad h z) (point a z) - A u v J t d (bad h z) (point b z) ≤
      (b - a) * endpoint D * Fintype.card V := by
  rw [decrease hn t _ hz ha hb hab]
  refine (setIntegral_mono_on (continuous_drop_time hn t d (bad h z) z).continuousOn.integrableOn_Icc
    continuousOn_const.integrableOn_Icc measurableSet_Icc
    (fun _ hs => drop_endpoint hn hd ht h hz ho (Set.Icc_subset_Icc ha hb hs))).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
