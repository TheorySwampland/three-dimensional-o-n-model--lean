module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report

/-! A fixed bounded-complexity mask can be examined at any depth
j negligible relative to the actual depth. Use the adjacent-depth
bounds for the same level as in the meeting estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Asymptotics Meet Meet.Weight Real
open scoped Topology

variable {ι Ω V R : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R] {S : Space Ω V R}
  {l : Filter ι} {x : ι → V} {f : ι → ℕ → V}
  {a A : ι → ℝ} {N : ι → ℕ} {τ : ℕ → ι}

theorem room_limit (ha : PositiveScale l a) (h : Room l a A N) :
    Tendsto A l atTop ∧ Tendsto N l atTop := by
  have hu : Tendsto A l atTop := by
    refine tendsto_atTop_mono' l ?_ ha.window_top
    simpa only [Nat.cast_one, one_mul] using! h.graphs 1
  refine ⟨hu, tendsto_atTop.mpr fun n => ?_⟩
  filter_upwards [hu.eventually_ge_atTop n, h.depths 1 le_rfl] with s hs hn
  exact Nat.cast_le.mp (hs.trans ((lower le_rfl ((Nat.cast_nonneg _).trans hs)).trans
    (Nat.cast_le.mpr hn)))

theorem moving_cut (h : Level l S A N x f) (hA : Tendsto A l atTop) (D : ℝ)
    (hτ : Tendsto τ atTop l)
    (hj : (fun j : ℕ => (j : ℝ)) =o[atTop] (fun j => (N (τ j) : ℝ))) :
    Tendsto (fun j => S.mask D (x (τ j)) - S.mask D (f (τ j) j)) atTop (𝓝 0) := by
  obtain ⟨C, hC, c, hc, K, hK, _, _, hs, _⟩ := h
  have ht : Tendsto (fun j : ℕ => exp (-c * j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hu := ht.const_mul (K / (1 - exp (-c)) + K)
  rw [mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hτ.eventually hs, (hA.comp hτ).eventually_ge_atTop D,
    eventually_ge_atTop (start C D), hj.bound zero_lt_one] with j ht' hD hJ hn
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  rw [norm_sub_rev]
  exact (ht'.cut hK (show D ≤ A (τ j) from hD)
    (fun _ hi => (start_mono hC hi).trans hJ) (Nat.cast_le.mp hn)).bound hc hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
