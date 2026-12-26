module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Gibbs
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic

/-! The global squared moment tends to the ordered value under every tilt negligible compared with the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open scoped Topology
open Cylinder.Periodic (T)
open FixedCenter.Large (prismMap)

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ+} {s : ι → ℝ}
  {N : ℕ+} {β ε : ℝ} {r : ℕ} [NeZero r]

theorem density_limit (r : ℕ) [NeZero r]
    (hs : Tendsto (fun i => |s i| / (L i).val) l (𝓝 0)) :
    Tendsto (fun i => |s i| / Fintype.card (T (r*(L i).val) (L i))) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun i => ?_) hs
  have hl := (L i).pos
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  simp only [T, Fintype.card_prod, ZMod.card]
  exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (NeZero.pos r)).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hl hl)))

theorem fluctuation_eq (r : ℕ) [NeZero r] (L : ℕ+) (s : ℝ) :
    L.val * fluctuation (T (r*L.val) L) s = √((|s| / L.val + 1 / (L.val : ℝ)) / r) := by
  have hL : 0 < (L.val : ℝ) := by exact_mod_cast L.pos
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  simp only [fluctuation, T, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  conv_lhs => lhs; rw [← Real.sqrt_sq hL.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

theorem fluctuation_limit (r : ℕ) [NeZero r]
    (hL : Tendsto (fun i => (L i).val) l atTop)
    (hs : Tendsto (fun i => |s i| / (L i).val) l (𝓝 0)) :
    Tendsto (fun i => (L i).val * fluctuation (T (r*(L i).val) (L i)) (s i)) l (𝓝 0) := by
  simp only [fluctuation_eq]
  have ht : Tendsto (fun i => ((L i).val : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hL
  simpa only [add_zero, zero_div, Real.sqrt_zero] using
    ((hs.add (ht.const_div_atTop 1)).div_const (r : ℝ)).sqrt

theorem fixed_scale (N : ℕ+) (β : ℝ) (r : ℕ) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ 6 * coefficient N β * ((4 + 2*(r:ℝ)) / √k) < ε := by
  have h := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (4 + 2*(r:ℝ))).const_mul (6 * coefficient N β)
  rw [mul_zero] at h
  exact ((eventually_gt_atTop (0 : ℕ)).and (h.eventually (gt_mem_nhds he))).exists

theorem moment_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hr : 0 < r)
    (hL : Tendsto (fun i => (L i).val) l atTop) (hev : ∀ᶠ i in l, Even (L i).val)
    (hs : Tendsto (fun i => |s i| / (L i).val) l (𝓝 0)) :
    Tendsto (fun i => moment N β (prismMap (r*(L i).val) (L i).val) (s i))
      l (𝓝 (spontaneousMagnetization N β ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk,hk'⟩ := fixed_scale N β r (half_pos he)
  have hV := density_limit r hs
  have hp := eventual_inj hr hL
  have hu := upper N β hV hp he
  have hd := lower hN hβ hV hp (half_pos he) _ (cube_nonempty hk)
  have hf := (((fluctuation_limit r hL hs).const_mul ((r:ℝ)+1)).const_add
    ((4+2*(r:ℝ)) / √k)).const_mul (6 * coefficient N β)
  rw [mul_zero, add_zero] at hf
  filter_upwards [hu, hd, hev, hL.eventually (eventually_ge_atTop k),
    hf.eventually (gt_mem_nhds hk')] with i hui hdi hli hki hfi
  have hq := estimate N hβ hr hli (s i) hk hki
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hdi, hq, hfi], by linarith only [hui]⟩


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
