module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Sequence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Choose

/-! Uniform convergence at each fixed delay, with an exponential
envelope, gives a small perturbation on every truncated past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Real Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Type*} {l : Filter σ} {K : σ → ℕ} {γ c C δ : ℝ}
    {W : σ → ℤ → ℕ → E →L[ℝ] E} {U : ℕ → E →L[ℝ] E}

def Close (n : ℕ) (U : ℕ → E →L[ℝ] E) (V : ℤ → ℕ → E →L[ℝ] E) (γ δ : ℝ) : Prop :=
  ∀ j ∈ interval n, ∑ k ∈ range (j+n).toNat,
    ‖U k - V j k‖ * discount γ (0-1-k) ≤ δ

theorem relative (hγ : 0 ≤ γ) (j : ℤ) (k : ℕ) :
    discount γ (j-1-k) ≤ discount γ j * discount γ (0-1-k) := by
  rw [show j-1-(k:ℤ) = j + (0-1-(k:ℤ)) by omega]
  exact shift_price hγ _ _

theorem delay_limit (h : Moving l K W U c C) (j : σ → ℤ) (hj : ∀ s, j s ∈ interval (K s))
    (k : ℕ) : Tendsto (fun s => W s (j s) k) l (𝓝 (U k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.limit k (ε/2) (half_pos hε)] with s hs
  rw [dist_zero_right,norm_norm]
  exact (hs _ (member.mp (hj s))).trans_lt (half_lt_self hε)

theorem delay_close (h : Moving l K W U c C) (hγ : 0 ≤ γ) (hc : γ < c) (hδ : 0 < δ) :
    ∀ᶠ s in l, Close (K s) U (W s) γ δ := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have hu (k : ℕ) : ‖U k‖ ≤ C * exp (-(c*k)) :=
    le_of_tendsto (delay_limit h (fun _ => 0) (fun _ => member.mpr (by simp)) k).norm
      (h.bound.mono fun _ hs => hs 0 (by simp) k)
  choose j hj hm using fun s k => exists_max_image (interval (K s))
    (fun j => ‖U k - W s j k‖) ⟨0,member.mpr (by simp)⟩
  let e (s : σ) (k : ℕ) := ‖U k - W s (j s k) k‖ * discount γ (0-1-k)
  have he (s : σ) (k : ℕ) : 0 ≤ e s k := mul_nonneg (norm_nonneg _) (discount_pos _ _).le
  have ht (k : ℕ) : Tendsto (fun s => e s k) l (𝓝 0) := by
    have ha := delay_limit h (fun s => j s k) (fun s => hj s k) k
    have hh := (tendsto_const_nhds (x := U k)).sub ha
    rw [sub_self] at hh
    simpa only [e,norm_zero,zero_mul] using hh.norm.mul_const (discount γ (0-1-k))
  have hb : ∀ᶠ s in l, ∀ k, ‖e s k‖ ≤
      (C+C)*exp (-(c*k))*exp (γ*((0:ℤ)-1-k).natAbs) := by
    filter_upwards [h.bound] with s hs k
    rw [Real.norm_of_nonneg (he s k),add_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (hu k) (hs _ (member.mp (hj s k)) k))) (discount_pos _ _).le
  have hsum := delay_summable (C := C+C) hγ hc 0
  have hv := tendsto_tsum_of_dominated_convergence (f := e) (g := fun _ => 0) hsum ht hb
  rw [tsum_zero] at hv
  filter_upwards [hb,hv.eventually_le_const hδ] with s hs hx i hi
  refine le_trans ?_ (((hsum.of_norm_bounded hs).sum_le_tsum (range (i+K s).toNat)
    (fun k _ => he s k)).trans hx)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hm s k i hi) (discount_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
