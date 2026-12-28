module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal

/-!
# Uniform exponential moments for a whole magnetic report
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Window

variable {m : ℕ} {C : ℝ}

theorem continuous (W : Window ν C m r) : Continuous W.signal :=
  continuous_pi fun _ => Signal.continuous_field _ _ _

theorem dependsOn (W : Window ν C m r) {σ τ : SpinConfiguration 2}
    (h : ∀ x ∈ box (3*r), σ x = τ x) : W.signal σ = W.signal τ :=
  funext fun j => Signal.field_dependsOn (box (3*r)) (W.weight j) (W.color j) h

theorem value_dependsOn (W : Window ν C m r) (noise : ProbabilityMeasure ℝ)
    (q : (Fin m → ℝ) → ℝ) : DependsOn (W.value noise q) (box (3*r) : Set Site) :=
  fun _ _ h => congrArg (Gap.Report.smooth noise q) (W.dependsOn h)

theorem value_test (W : Window ν C m r) (noise : ProbabilityMeasure ℝ)
    {q : (Fin m → ℝ) → ℝ} (hq : Gap.Report.Test q 1) :
    Measurable (W.value noise q) ∧ ∀ σ, |W.value noise q σ| ≤ 1 :=
  ⟨(Gap.Report.smooth_test noise hq).1.comp W.continuous.measurable,
    fun σ => (Gap.Report.smooth_test noise hq).2 (W.signal σ)⟩

theorem coordinate (W : Window ν C m r) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hr : 1 ≤ r) (i : Fin m) :
    (∫ σ, Real.exp (Signal.rate (27*C^2) * (W.signal σ i)^2)
      ∂(freeCube (2*(3*r))).toMeasure) ≤ 2 := by
  have hr' : 1 ≤ ((3*r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3*r by omega)
  refine (Signal.integral_exp_sq_of_box (s := box (3*r)) (x₀ := 0)
    (w := W.weight i) hν hr' hC (fun x hx => ?_) (fun x _ => ?_) (W.color i)).2 _
      (Cut.box_subset (by omega))
  · simpa only [sub_zero, Nat.floor_natCast] using hx
  · simpa only [Fold.scale, Nat.floor_natCast, div_eq_mul_inv] using W.bound i x

theorem exp_norm (v : Fin m → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a * ‖v‖ ^ 2) ≤ 1 + ∑ i, Real.exp (a * (v i) ^ 2) := by
  by_cases h : (Finset.univ : Finset (Fin m)).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ (fun j => ‖v j‖) h
    have hn := (pi_norm_le_iff_of_nonneg (norm_nonneg (v i))).mpr
      fun j => hm j (Finset.mem_univ _)
    have hs : Real.exp (a * ‖v‖ ^ 2) ≤ Real.exp (a * (v i) ^ 2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [Real.norm_eq_abs, sq_abs] at hh
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ha)
    exact hs.trans ((Finset.single_le_sum (f := fun j => Real.exp (a * (v j) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) hi).trans (le_add_of_nonneg_left zero_le_one))
  · have hv : v = 0 := funext fun i => False.elim (h ⟨i, Finset.mem_univ _⟩)
    rw [hv, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem exponential (W : Window ν C m r) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hr : 1 ≤ r) :
    (∫ σ, Real.exp (Signal.rate (27*C^2) * ‖W.signal σ‖^2)
      ∂(freeCube (2*(3*r))).toMeasure) ≤ 1 + (m:ℝ)*2 := by
  let a := Signal.rate (27*C^2)
  let μ := (freeCube (2*(3*r))).toMeasure
  let F (i : Fin m) (σ : SpinConfiguration 2) := Real.exp (a * (W.signal σ i)^2)
  have hi (i : Fin m) : Integrable (F i) μ :=
    (continuous_const.mul (((continuous_apply i).comp W.continuous).pow 2)).rexp
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => Real.exp (a * ‖W.signal σ‖^2)) μ :=
    (continuous_const.mul (W.continuous.norm.pow 2)).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hs : Integrable (fun σ => ∑ i, F i σ) μ := integrable_finsetSum _ (fun i _ => hi i)
  refine (integral_mono hj ((integrable_const 1).add hs) (fun σ =>
    exp_norm (W.signal σ) (Signal.rate_pos _).le)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hs, integral_finsetSum _ (fun i _ => hi i)]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => W.coordinate hν hC hr i)
  simpa [μ, F, a] using add_le_add_right hh (1 : ℝ)

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
