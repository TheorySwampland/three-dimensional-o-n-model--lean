module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Product

/-! # Interpolation in a product of disks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation

open Finset Metric Function
open Chart (node weight product interpolate)

variable {ι : Type} [Fintype ι] {m : ℕ} {u d t q M E : ℝ}

theorem node_weight (hd : 0 < d) (hn : ∀ j ≤ m, ‖node u d j‖ ≤ m*d)
    {z : ℂ} (hz : ‖z‖ ≤ m*d) :
    ∑ j ∈ range (m+1), ‖weight m u d z j‖ ≤ Real.exp (5*m) := by
  have hv (j : ℕ) (hj : j ≤ m) : ‖z - node u d j‖ ≤ 2 * m * d :=
    (norm_sub_le _ _).trans ((add_le_add hz (hn j hj)).trans_eq (by ring))
  refine (Chart.sum_weight_bound (by norm_num : (0:ℝ) ≤ 2) hd hv).trans ?_
  have he : (2:ℝ)*2*Real.exp 1 ≤ Real.exp 5 := by
    rw [show (5:ℝ) = 4+1 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 4])
      (Real.exp_pos _).le
  rw [mul_comm (5:ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) he m

private theorem section_error [DecidableEq ι] {F : (ι → ℂ) → ℂ}
    (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hm : 0 ≤ M)
    (hd : 0 < d) (hs : (m:ℝ)*d ≤ q*t)
    (hf : Differentiable ℂ F) (hb : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 2*t) → ‖F z‖ ≤ M)
    (hn : ∀ j ≤ m, ‖node u d j‖ ≤ m*d)
    (y : ι → ℂ) (hy : ∀ i, ‖y i‖ ≤ m*d) (i : ι) :
    ‖interpolate m u d (fun w => F (update y i w)) (y i) - F y‖ ≤
      Real.exp (5*m) * (4 * M * q^m) := by
  have hupdate : Differentiable ℂ (fun w => update y i w) := by
    refine differentiable_pi.mpr fun j => ?_
    by_cases h : j = i
    · subst j
      simp only [update_self]
      exact differentiable_id
    simp only [update_of_ne h]
    exact differentiable_const _
  have hdisk (w : ℂ) (hw : w ∈ ball (0:ℂ) (2*t)) : ‖F (update y i w)‖ ≤ M := by
    apply hb
    intro j
    by_cases h : j = i
    · subst j
      rw [update_self]
      exact (mem_ball_zero_iff.mp hw).le
    rw [update_of_ne h]
    exact (hy j).trans (hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hq']) ht.le))
  have he := Chart.interpolation_error ht hm hq hq'
    (hf.comp hupdate).differentiableOn hdisk
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (5:ℝ)*m)) hd
    (fun j hj => (hn j hj).trans hs) ((hy i).trans hs) (node_weight hd hn (hy i))
  simpa only [Function.comp_def, update_eq_self] using he

/-- Tensor interpolation at the origin in a translated coordinate grid. -/
theorem tensor (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hm : 0 ≤ M) (he : 0 ≤ E)
    (hd : 0 < d) (hs : (m:ℝ)*d ≤ q*t)
    (u : ι → ℝ) (F : (ι → ℂ) → ℂ)
    (hf : Differentiable ℂ F) (hb : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 2*t) → ‖F z‖ ≤ M)
    (hn : ∀ i, ∀ j ≤ m, ‖node (u i) d j‖ ≤ m*d)
    (hg : ∀ z : ι → ℂ, (∀ i, ∃ j ≤ m, z i = node (u i) d j) → ‖F z‖ ≤ E) :
    ‖F 0‖ ≤ Real.exp (5*m) ^ Fintype.card ι * E +
      Fintype.card ι * Real.exp (5*m) ^ Fintype.card ι * (4 * M * q^m) := by
  classical
  have hB := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (5:ℝ)*m)
  have hz (i : ι) : ‖(0 : ι → ℂ) i‖ ≤ m*d := by
    rw [Pi.zero_apply, norm_zero]
    positivity
  have hp := Chart.product_bound (u := u) (d := fun _ => d)
    (S := fun i => {z | ∃ j ≤ m, z = node (u i) d j})
    (zero_le_one.trans hB) he (fun _ j hj => ⟨j,hj,rfl⟩) hg
    univ.nodup_toList (z := 0) (fun i _ => node_weight hd (hn i) (hz i)) (by simp)
  have hr := Chart.product_error (u := u) (d := fun _ => d) (S := fun _ => {z | ‖z‖ ≤ m*d})
    hB (E := 4*M*q^m) (by positivity) hn (fun i _ hw => node_weight hd (hn i) hw)
    (fun y hy i => section_error ht hq hq' hm hd hs hf hb (hn i) y hy i) univ.toList hz
  rw [length_toList, card_univ] at hp hr
  have hu := norm_le_norm_sub_add (F 0) (product m u (fun _ => d) univ.toList F 0)
  rw [norm_sub_rev, add_comm] at hu
  exact hu.trans (add_le_add hp hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation
end
