module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Global
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Near
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Newton
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith

/-! Smooth cutoffs of large cubes, and a source of mean zero with a given smooth
potential of compact support, continuity/stiffness.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open MeasureTheory
open QFTInfra.Foundation (Point)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Within)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair negativeLaplace newtonPair_smul_right
  hasCompactSupport_negativeLaplace)
open scoped LineDeriv ContDiff

theorem exists_cutoff (m : ℕ) (hm : 1 ≤ m) : ∃ χ : RealTest, IsCutoff (m + 1) m χ := by
  let b : ContDiffBump (0 : Point 2) := ⟨m, m + 1, by exact_mod_cast hm, by linarith⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap hb
  have e (x : Point 2) : χ x = b x := rfl
  refine ⟨χ, fun x hx => ?_, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := hx
    refine b.zero_of_le_dist ?_
    have h1 := dist_le_pi_dist x 0 i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero] at h1
    push_cast at hi
    exact hi.le.trans h1
  · refine b.one_of_mem_closedBall ?_
    exact (dist_pi_le_iff (Nat.cast_nonneg m)).mpr fun i => by
      rw [Real.dist_eq, Pi.zero_apply, sub_zero]
      exact hx i

theorem exists_within {f : RealTest} (hf : HasCompactSupport (⇑f)) : ∃ m : ℕ, 1 ≤ m ∧ Within m f := by
  obtain ⟨ρ, hρ⟩ := hf.isBounded.exists_norm_le
  refine ⟨max 1 ⌈ρ⌉₊, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hx
  by_contra hn
  have h1 := (norm_le_pi_norm x i).trans (hρ x (subset_tsupport _ hn))
  rw [Real.norm_eq_abs] at h1
  have h2 : ρ ≤ (max 1 ⌈ρ⌉₊ : ℕ) := (Nat.le_ceil ρ).trans (by exact_mod_cast le_max_right _ _)
  linarith

/-- The integral of a derivative vanishes. -/
theorem integral_derivative (h : RealTest) (v : Point 2) : ∫ x, (∂_{v} h) x = 0 := by
  have e (x : Point 2) : (∂_{v} h) x = 1 * fderiv ℝ h x v := by
    rw [one_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure (Point 2)))
    (f := fun _ : Point 2 => (1:ℝ)) (g := h) (v := v) (by simp) (by
      refine (∂_{v} h).integrable.congr (ae_of_all _ fun x => e x)) (by simpa using h.integrable)
    (fun x _ => differentiableAt_const _) fun x _ => h.differentiable x
  simp only [e]
  rw [h1]
  simp

theorem integral_negativeLaplace (b : RealTest) : ∫ x, negativeLaplace b x = 0 := by
  have e (x : Point 2) : negativeLaplace b x =
      -∑ i : Fin 3, (∂_{(Pi.single i 1 : Point 2)} (∂_{(Pi.single i 1 : Point 2)} b)) x := by
    simp only [negativeLaplace, neg_apply, sum_apply]
  simp only [e]
  rw [integral_neg, integral_finsetSum _ fun i _ => SchwartzMap.integrable _]
  simp [integral_derivative]

/-- A bounded source of mean zero whose potential is a multiple of a given test. -/
theorem exists_source {b : RealTest} (hb : HasCompactSupport (⇑b)) : ∃ (s : ℝ) (g : RealTest) (L : ℕ),
    0 < s ∧ 1 ≤ L ∧ Within L g ∧ HasCompactSupport (⇑g) ∧ (∀ x, |g x| ≤ 1) ∧ ∫ x, g x = 0 ∧
      ∀ f : RealTest, newtonPair f g = ∫ x, f x * (s • b) x := by
  have hc := hasCompactSupport_negativeLaplace hb
  obtain ⟨a, ha, ha'⟩ := exists_test_bound hc
  let s := (a + 1)⁻¹
  have hs : 0 < s := by positivity
  let g : RealTest := s • negativeLaplace b
  have e (x : Point 2) : g x = s * negativeLaplace b x := rfl
  have hg : HasCompactSupport (⇑g) := HasCompactSupport.intro hc fun x hx => by
    rw [e, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨L, hL, hgL⟩ := exists_within hg
  refine ⟨s, g, L, hs, hL, hgL, hg, fun x => ?_, ?_, fun f => ?_⟩
  · rw [e, abs_mul, abs_of_pos hs, inv_mul_le_iff₀ (by positivity), mul_one]
    linarith [ha' x]
  · simp only [e]
    rw [integral_const_mul, integral_negativeLaplace, mul_zero]
  · rw [newtonPair_smul_right, Amplitude.newtonPair_negativeLaplace, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change s * (f x * b x) = f x * (s * b x)
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
