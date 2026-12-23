module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Rayleigh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Exponentiate a finite family of quadratic tilts. Each site direction is applied many times with a small amplitude, so the finite product of factors converges boundedly to an exponential weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics.LeeYang
open Truncation (tags continuous_tags)
variable {J K : Type*} [Fintype J] [Fintype K] {N : ℕ+} {i : Fin N} {v e w : Axis J N → ℝ}
  {H : (J → Spin N) → ℝ} {k : List (Axis J N → ℝ)} {u : K → Axis J N → ℝ} {ψ : K → ℝ}

omit [Fintype J] in
theorem scale_causal (hv : v ∈ causal J i) {r : ℝ} (hr : 0 ≤ r) : r • v ∈ causal J i := by
  refine ⟨by simp [hv.1],fun j => ⟨mul_nonneg hr (hv.2 j).1,?_⟩⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hv.2 j).2 (sq_nonneg r)

/-- The exponent of a quadratic tilt with site amplitudes ψ in the directions u. -/
def exponent (i : Fin N) (u : K → Axis J N → ℝ) (ψ : K → ℝ) (σ : J → Spin N) : ℂ :=
  ∑ y, (ψ y : ℂ) * -(signal i (u y) σ)^2

/-- The mean of an inserted list under an exponential quadratic tilt, at the base point v. -/
def tilted (H : (J → Spin N) → ℝ) (i : Fin N) (u : K → Axis J N → ℝ) (ψ : K → ℝ)
    (v : Axis J N → ℝ) (k : List (Axis J N → ℝ)) : ℝ :=
  mean H (fun σ => (Complex.exp (exponent i u ψ σ) * tags i k σ *
    Complex.exp (signal i v σ)).re)

/-- Repeat every direction m times with amplitude the root of ψ/m. -/
def steps (u : K → Axis J N → ℝ) (ψ : K → ℝ) (m : ℕ) : List (Axis J N → ℝ) :=
  Finset.univ.toList.flatMap fun y => List.replicate m (Real.sqrt (ψ y / m) • u y)

theorem factors_steps (i : Fin N) (u : K → Axis J N → ℝ) (hψ : 0 ≤ ψ) (m : ℕ)
    (σ : J → Spin N) :
    factors i (steps u ψ m) σ =
      ∏ y, (1 + ((ψ y : ℂ) * -(signal i (u y) σ)^2) / m)^m := by
  have hf (l : List K) : factors i (l.flatMap fun y =>
      List.replicate m (Real.sqrt (ψ y / m) • u y)) σ =
      (l.map fun y => (1 + ((ψ y : ℂ) * -(signal i (u y) σ)^2) / m)^m).prod := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      have hs : ((Real.sqrt (ψ y / m) : ℝ) : ℂ)^2 = (ψ y : ℂ) / m := by
        rw [← Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (hψ y) (Nat.cast_nonneg m)),
          Complex.ofReal_div,Complex.ofReal_natCast]
      rw [factors] at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_replicate,
        List.prod_replicate,List.map_cons,List.prod_cons,factor,signal_smul,mul_pow,hs]
      congr 2
      ring
  rw [steps,hf,Finset.prod_map_toList]

theorem power_bound (z : ℂ) (m : ℕ) : ‖(1 + z / m)^m‖ ≤ Real.exp ‖z‖ := by
  rcases m.eq_zero_or_pos with rfl|hm
  · simp
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [norm_pow]
  calc
    ‖1 + z / m‖^m ≤ (Real.exp (‖z‖/m))^m := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) m
      rw [norm_one,norm_div,Complex.norm_natCast,add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ‖z‖ := by rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hm']

theorem factors_limit (i : Fin N) (u : K → Axis J N → ℝ) (hψ : 0 ≤ ψ) (σ : J → Spin N) :
    Tendsto (fun m => factors i (steps u ψ m) σ) atTop
      (𝓝 (Complex.exp (exponent i u ψ σ))) := by
  simp_rw [factors_steps i u hψ]
  rw [exponent,Complex.exp_sum]
  exact tendsto_finsetProd _ fun y _ => _root_.Complex.tendsto_one_add_div_pow_exp _

theorem factors_bound (i : Fin N) (u : K → Axis J N → ℝ) (hψ : 0 ≤ ψ) (m : ℕ)
    (σ : J → Spin N) :
    ‖factors i (steps u ψ m) σ‖ ≤
      ∏ y, Real.exp ‖(ψ y : ℂ) * -(signal i (u y) σ)^2‖ := by
  rw [factors_steps i u hψ,norm_prod]
  gcongr with y _
  exact power_bound _ _

theorem reading_limit (hH : Continuous H) (i : Fin N) (u : K → Axis J N → ℝ) (hψ : 0 ≤ ψ)
    (v : Axis J N → ℝ) (k : List (Axis J N → ℝ)) :
    Tendsto (fun m => reading H i (steps u ψ m) v k) atTop (𝓝 (tilted H i u ψ v k)) := by
  refine Tendsto.div_const ?_ _
  let b := fun σ => (∏ y, Real.exp ‖(ψ y : ℂ) * -(signal i (u y) σ)^2‖) *
    ‖tags i k σ‖ * ‖Complex.exp (signal i v σ)‖ * Real.exp (H σ)
  have hb : Continuous b :=
    (((continuous_finsetProd _ fun y _ => Real.continuous_exp.comp
      (continuous_const.mul ((continuous_signal i (u y)).pow 2).neg).norm).mul
      (continuous_tags i k).norm).mul
      (Complex.continuous_exp.comp (continuous_signal i v)).norm).mul
      (Real.continuous_exp.comp hH)
  refine tendsto_integral_of_dominated_convergence b (fun m => ?_)
    (hb.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun m => .of_forall fun σ => ?_) (.of_forall fun σ => ?_)
  · exact ((Complex.continuous_re.comp (((continuous_factors i _).mul (continuous_tags i k)).mul
      (Complex.continuous_exp.comp (continuous_signal i v)))).mul
      (Real.continuous_exp.comp hH)).aestronglyMeasurable
  · rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos (H σ)).le]
    refine mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (Real.exp_pos _).le
    rw [norm_mul,norm_mul]
    gcongr
    exact factors_bound i u hψ m σ
  · exact ((Complex.continuous_re.tendsto _).comp (((factors_limit i u hψ σ).mul_const _).mul_const
      _)).mul_const _

/-- Rayleigh comparison under an exponential tilt in causal directions. The base point is any
real source and the compared directions are causal. -/
theorem rayleigh [Nonempty J] (h : Admits i H) (hu : ∀ y, u y ∈ causal J i) (hψ : 0 ≤ ψ)
    (hv : v none = 0) (he : e ∈ causal J i) (hw : w ∈ causal J i)
    (hk : ∀ a ∈ k, a ∈ causal J i) :
    tilted H i u ψ v (e::w::k) * tilted H i u ψ v k ≤
      tilted H i u ψ v (w::k) * tilted H i u ψ v (e::k) := by
  have ht (j) := reading_limit h.1 i u hψ v j
  refine le_of_tendsto_of_tendsto' ((ht _).mul (ht _)) ((ht _).mul (ht _)) fun m => ?_
  refine rayleigh_causal h hv he hw (fun a ha => ?_) hk
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp ha
  rw [(List.mem_replicate.mp hy).2]
  exact scale_causal (hu y) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end
