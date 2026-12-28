module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A symmetric second difference of a smooth radial vector costs two
powers of the displacement, including for Hilbert-valued vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

private theorem vanishing_slope (hf : ContDiffAt ℝ ∞ f 0) (hd : HasDerivAt f 0 0) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖f h - f 0‖ ≤ C * h ^ 2 := by
  have he := (hf.of_le (m := 2) (by simp)).eventually (by simp)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (s := Ici (0 : ℝ)) he : _ ∈ 𝓝[≥] (0 : ℝ))
  have hreg : ContDiffOn ℝ 2 f (Icc 0 b) := fun x hx =>
    (show ContDiffAt ℝ 2 f x from hb' hx).contDiffWithinAt
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hreg
  have hh : derivWithin f (Icc 0 b) 0 = 0 :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb _ (left_mem_Icc.mpr hb.le))
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hb)] with h h₀ h₁
  have ht := hC h ⟨le_of_lt h₀, h₁.le⟩
  rw [taylorWithinEval_succ f 0, taylor_within_zero_eval, Nat.zero_add,
    iteratedDerivWithin_one, hh, smul_zero, add_zero, sub_zero] at ht
  exact ht

theorem even_difference (hf : ContDiffAt ℝ ∞ f 0) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖f h + f (-h) - (2 : ℝ) • f 0‖ ≤ C * h ^ 2 := by
  have hs : ContDiffAt ℝ ∞ (fun h => f (-h)) 0 := by
    have h : ContDiffAt ℝ ∞ f (-(0 : ℝ)) := by simpa
    exact h.comp 0 (f := fun x => -x) (by fun_prop)
  have hd := (hf.differentiableAt (by simp)).hasDerivAt
  have he := hd.scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  have hz : HasDerivAt (fun h => f h + f (-h)) 0 0 := by
    have h := hd.add he
    rw [neg_smul, one_smul, add_neg_cancel] at h
    exact h
  simpa only [neg_zero, two_smul] using vanishing_slope (hf.add hs) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end
