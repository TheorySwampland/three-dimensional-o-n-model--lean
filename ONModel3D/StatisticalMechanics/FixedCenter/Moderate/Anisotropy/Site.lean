module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith

/-! The conditional mean of a pendant is a fixed multiple of the lattice spin,
up to the size of the one-site terms, critical-state/work/moderate.md,
section three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {ψ : Spin N → ℝ} {b : Fin N} {δ : ℝ}


theorem abs_pull_le (hψ : Continuous ψ) (u : Spin N) : |pull ψ b u| ≤ 1 := by
  rw [pull, abs_div, abs_of_pos (weigh_pos hψ u), div_le_one (weigh_pos hψ u)]
  have h := integrable_factor hψ u (continuous_const (y := (1:ℝ)))
  simp only [one_mul] at h
  refine abs_integral_le_integral_abs.trans
    (integral_mono (integrable_factor hψ u (continuous_value b)).abs h fun t => ?_)
  dsimp only
  rw [abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_value_le b t)

private theorem abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ δ) (hδ : δ ≤ 1) :
    |Real.exp x - 1| ≤ 3 * δ * Real.exp x := by
  have h0 : 0 ≤ δ := (abs_nonneg x).trans hx
  have hp := Real.exp_pos x
  have h1 := Real.add_one_le_exp x
  have h2 : 1 ≤ 3 * Real.exp x := by
    have h : Real.exp (-x) ≤ 3 := (Real.exp_le_exp.mpr ((neg_le_abs x).trans (hx.trans hδ))).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
    calc (1:ℝ) = Real.exp (-x) * Real.exp x := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h hp.le
  have h3 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h4 : (1 - x) * Real.exp x ≤ 1 := by
    calc _ ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_right h3 hp.le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hl := abs_le.mp hx
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  · nlinarith [mul_le_mul_of_nonneg_right hl.2 hp.le, mul_nonneg h0 hp.le]

theorem abs_pull_sub_le (hψ : Continuous ψ) (hδ : ∀ t, |ψ t| ≤ δ) (u : Spin N) :
    |pull ψ b u - pull (fun _ => 0) b u| ≤ 6 * δ := by
  have hz : Continuous fun _ : Spin N => (0:ℝ) := continuous_const
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (hδ u)
  rcases le_total δ 1 with h1 | h1
  swap
  · have := abs_sub (pull ψ b u) (pull (fun _ => 0) b u)
    linarith [abs_pull_le (b := b) hψ u, abs_pull_le (b := b) hz u]
  let m := pull (fun _ => 0) b u
  let e (t : Spin N) := Real.exp (⟪u.val, t.val⟫_ℝ + ψ t)
  let f (t : Spin N) := Real.exp (⟪u.val, t.val⟫_ℝ + 0)
  have hm : |m| ≤ 1 := abs_pull_le hz u
  have hc : Continuous fun t : Spin N => t.val b - m := (continuous_value b).sub continuous_const
  have he : Integrable (fun t => (t.val b - m) * e t) (sphereLaw N) := integrable_factor hψ u hc
  have hf : Integrable (fun t => (t.val b - m) * f t) (sphereLaw N) := integrable_factor hz u hc
  have hs {φ : Spin N → ℝ} (hφ : Continuous φ) :
      ∫ t, (t.val b - m) * Real.exp (⟪u.val, t.val⟫_ℝ + φ t) ∂sphereLaw N =
        (pull φ b u - m) * weigh φ u := by
    have hi := integrable_factor hφ u (continuous_const (y := m))
    simp only [sub_mul]
    rw [integral_sub (integrable_factor hφ u (continuous_value b)) hi, integral_const_mul, pull,
      div_mul_cancel₀ _ (weigh_pos hφ u).ne']
    rfl
  have h2 : ∫ t, (t.val b - m) * f t ∂sphereLaw N = 0 := by
    rw [show (∫ t, (t.val b - m) * f t ∂sphereLaw N) = _ from hs hz, sub_self, zero_mul]
  have h3 : |(pull ψ b u - m) * weigh ψ u| ≤ 6 * δ * weigh ψ u := by
    rw [← hs hψ, ← sub_zero (∫ t, _ ∂sphereLaw N), ← h2, ← integral_sub he hf]
    have hw := integrable_factor hψ u (continuous_const (y := 6 * δ))
    rw [weigh, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (he.sub hf).abs hw fun t => ?_)
    dsimp only [e, f]
    rw [← mul_sub, Real.exp_add, Real.exp_add, Real.exp_zero, ← mul_sub, abs_mul, abs_mul,
      Real.abs_exp]
    have h4 : |t.val b - m| ≤ 2 := (abs_sub _ _).trans (by linarith [abs_value_le b t])
    calc _ ≤ 2 * (Real.exp ⟪u.val, t.val⟫_ℝ * (3 * δ * Real.exp (ψ t))) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (hδ t) h1)
            (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_two
      _ = _ := by ring
  rw [abs_mul, abs_of_pos (weigh_pos hψ u)] at h3
  exact le_of_mul_le_mul_right h3 (weigh_pos hψ u)

/-- Any two directions are exchanged by an isometry. -/
private theorem exists_turn (e u : Spin N) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotatePoint U e = u :=
  ⟨(ℝ ∙ (e.val - u.val))ᗮ.reflection, Subtype.ext (Submodule.reflection_sub
    ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere u).symm))⟩

private def moment (u : Spin N) : SpinSpace N :=
  ∫ t, Real.exp ⟪u.val, t.val⟫_ℝ • t.val ∂sphereLaw N

private theorem moment_turn (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (u : Spin N) :
    moment (rotatePoint U u) = U (moment u) := by
  have h := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    (fun t => Real.exp ⟪(rotatePoint U u).val, t.val⟫_ℝ • t.val)
  rw [moment, ← h, moment]
  have hc := U.toContinuousLinearEquiv.integral_comp_comm (μ := sphereLaw N)
    (fun t : Spin N => Real.exp ⟪u.val, t.val⟫_ℝ • t.val)
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) hc
  change Real.exp ⟪U u.val, U t.val⟫_ℝ • U t.val = U (Real.exp ⟪u.val, t.val⟫_ℝ • t.val)
  rw [U.inner_map_map, map_smul]

private theorem moment_mem (u : Spin N) : moment u = ⟪u.val, moment u⟫_ℝ • u.val := by
  have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
  have hr : (ℝ ∙ u.val).reflection u.val = u.val :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have h := moment_turn (ℝ ∙ u.val).reflection u
  rw [show rotatePoint (ℝ ∙ u.val).reflection u = u from Subtype.ext hr] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.reflection_eq_self_iff _).mp h.symm)
  rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp

private theorem moment_apply (u : Spin N) (b : Fin N) :
    moment u b = ∫ t, t.val b * Real.exp (⟪u.val, t.val⟫_ℝ + 0) ∂sphereLaw N := by
  have hc : Continuous fun t : Spin N => Real.exp ⟪u.val, t.val⟫_ℝ • t.val :=
    (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).rexp.smul continuous_subtypeVal
  have h := (EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm
    (hc.integrable_of_hasCompactSupport (μ := sphereLaw N) (.of_compactSpace _))
  refine h.symm.trans (integral_congr_ae (.of_forall fun t => ?_))
  change Real.exp ⟪u.val, t.val⟫_ℝ * t.val b =
    t.val b * Real.exp (⟪u.val, t.val⟫_ℝ + 0)
  rw [add_zero, mul_comm]

/-- The conditional mean of an isotropic pendant is a fixed multiple of the lattice spin. -/
theorem exists_slope (N : ℕ+) : ∃ κ : ℝ, |κ| ≤ 1 ∧
    ∀ (u : Spin N) (b : Fin N), pull (fun _ => 0) b u = κ * u.val b := by
  let e : Spin N := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hz : Continuous fun _ : Spin N => (0:ℝ) := continuous_const
  have h (u : Spin N) (b : Fin N) :
      pull (fun _ => 0) b u = ⟪e.val, moment e⟫_ℝ / weigh (fun _ => 0) e * u.val b := by
    obtain ⟨U, rfl⟩ := exists_turn e u
    have hw : weigh (fun _ => 0) (rotatePoint U e) = weigh (fun _ => 0) e := by
      have h := (rotateSpin_measurePreserving U).integral_comp
        (rotateSpin U).measurableEmbedding
        (fun t => Real.exp (⟪(rotatePoint U e).val, t.val⟫_ℝ + 0))
      rw [weigh, ← h, weigh]
      refine integral_congr_ae (.of_forall fun t => ?_)
      change Real.exp (⟪U e.val, U t.val⟫_ℝ + 0) = _
      rw [U.inner_map_map]
    have hi : ⟪(rotatePoint U e).val, moment (rotatePoint U e)⟫_ℝ = ⟪e.val, moment e⟫_ℝ := by
      rw [moment_turn]
      exact U.inner_map_map _ _
    rw [pull, ← moment_apply, moment_mem, hi, hw]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨_, ?_, h⟩
  have h1 := h e 0
  rw [show e.val 0 = 1 by simp [e], mul_one] at h1
  exact h1 ▸ abs_pull_le hz e

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
