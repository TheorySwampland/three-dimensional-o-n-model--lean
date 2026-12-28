module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Bound
public import UniqueCFT.Analysis.Modular.Logarithm.Strip
import UniqueCFT.Analysis.Modular.Limit.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair a bounded strip trajectory with a reversed, regularized
modular orbit. The upper Tomita identity is used on the moving real
vector. Both resulting scalar edges have a fixed low-frequency cutoff
on the anchor, independent of the moving trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter UniqueCFT.Modular UniqueCFT.Modular.Borchers UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Logarithm (smooth_top)
open scoped Real Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {X : ℂ → E}

def pairing (S : StandardSubspace E) (X : ℂ → E) (n : ℕ) (z : ℂ) : ℂ :=
  ⟪polar S (X 0), smooth S n (π * I - z) (X z)⟫_ℂ

theorem pairing_bounded (S : StandardSubspace E) (h : Bounded X) (n : ℕ) :
    Bounded (pairing S X n) := by
  let L := fun z : ℂ => smooth S n (π * I - z)
  have hd : Differentiable ℂ L := (smooth_differentiable S n).comp
    (differentiable_const _ |>.sub differentiable_id)
  obtain ⟨C, hc, hC⟩ := smooth_bound S n
  obtain ⟨B, _, hB⟩ := h.bound
  refine Bounded.of_bound
    ((innerSL ℂ (polar S (X 0))).differentiable.comp_differentiableOn
      (hd.differentiableOn.clm_apply h.diff))
    ((innerSL ℂ (polar S (X 0))).continuous.comp_continuousOn
      (hd.continuous.continuousOn.clm_apply h.continuous))
    (B := ‖X 0‖ * (C * B)) ?_
  intro z hz
  have hw : (π : ℂ) * I - z ∈ strip := by
    change 0 ≤ _ ∧ _ ≤ π
    simp only [sub_im, mul_I_im, ofReal_re]
    exact ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  apply (norm_inner_le_norm ..).trans
  rw [(polar S).norm_map]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _ (hC _ hw) _).trans
    (mul_le_mul_of_nonneg_left (hB z hz) hc)) (norm_nonneg _)

theorem pairing_lower (hx : ∀ t : ℝ, X t ∈ S.toClosedSubmodule) (n : ℕ) (t : ℝ) :
    pairing S X n t = ⟪X t, motion S t (low S n (X 0))⟫_ℂ := by
  have he (u v : E) : ⟪polar S u, polar S v⟫_ℂ = ⟪v, u⟫_ℂ := conjugation_inner S u v
  rw [pairing, show (π : ℂ) * I - t = ((-t : ℝ) : ℂ) + π * I by push_cast; ring,
    smooth_top (Graph.fixed (hx t)), he, motion_inner, neg_neg, low_inner,
    motion_low_apply]

theorem pairing_upper (S : StandardSubspace E) (X : ℂ → E) (n : ℕ) (t : ℝ) :
    pairing S X n (t + π * I) =
      ⟪motion S t (low S n (polar S (X 0))), X (t + π * I)⟫_ℂ := by
  rw [pairing, show (π : ℂ) * I - (t + π * I) = ((-t : ℝ) : ℂ) by push_cast; ring,
    smooth_real, ← motion_inner, ← low_inner, motion_low_apply]

theorem pairing_close (h : Bounded X) (hx : ∀ t : ℝ, X t ∈ S.toClosedSubmodule) :
    UniformCauchySeqOn (pairing S X) atTop strip := by
  obtain ⟨B, hb, hB⟩ := h.bound
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hc (y : E) := Metric.cauchySeq_iff.mp (low_tendsto S y).cauchySeq
    (ε / 2 / B) (by positivity)
  obtain ⟨a, ha⟩ := hc (X 0)
  obtain ⟨b, hb'⟩ := hc (polar S (X 0))
  refine ⟨max a b, fun m hm n hn z hz => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine ((pairing_bounded S h m).sub (pairing_bounded S h n)).maximum ?_ ?_ hz
  · intro t
    rw [pairing_lower hx, pairing_lower hx, ← inner_sub_right, ← map_sub]
    have hu := ha m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    rw [dist_eq_norm, lt_div_iff₀' hb] at hu
    apply (norm_inner_le_norm ..).trans
    rw [(motion S _).norm_map]
    exact (mul_le_mul_of_nonneg_right (hB _ (base_point t)) (norm_nonneg _)).trans hu.le
  intro t
  rw [pairing_upper, pairing_upper, ← inner_sub_left, ← map_sub]
  have hu := hb' m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_eq_norm, lt_div_iff₀ hb] at hu
  apply (norm_inner_le_norm ..).trans
  rw [(motion S _).norm_map]
  exact (mul_le_mul_of_nonneg_left (hB _ (top_point t)) (norm_nonneg _)).trans hu.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
