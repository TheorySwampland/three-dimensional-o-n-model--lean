module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Interval

/-! # Preserving a directed time gap on the interpolation polydisk -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation

variable {N R γ η : ℝ}

theorem disk_margin (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) :
    64 * R^(-(1/5:ℝ)) ≤ R^(-(1/8:ℝ)) := by
  have hp := (exp_pos _).trans_le hr
  have h₁ := (le_log_iff_exp_le hp).mpr hr
  have h₂ : N ≤ N^200 := le_self_pow₀ (by linarith only [hn]) (by decide)
  have he : 64 ≤ R^(3/40:ℝ) := by
    rw [rpow_def_of_pos hp]
    linarith only [hn,h₁,h₂,add_one_le_exp (log R * (3/40))]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R^(-(1/5:ℝ)))).trans_eq ?_
  rw [← rpow_add hp, show (3/40:ℝ)+ -(1/5) = -(1/8) by norm_num]

theorem disk_time (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hγη : 4 * R^(-(1/8:ℝ)) ≤ γ*η)
    {x y : ℝ} {X Y : ℂ} (hxy : γ*η ≤ y-x)
    (hx : ‖X-(x:ℂ)‖ ≤ R^(-(1/5:ℝ))) (hy : ‖Y-(y:ℂ)‖ ≤ R^(-(1/5:ℝ))) :
    γ*η/2 ≤ (Y-X).re := by
  have h₁ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hx)
  have h₂ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hy)
  rw [Complex.sub_re, Complex.ofReal_re] at h₁ h₂
  rw [Complex.sub_re]
  have hp := (exp_pos _).trans_le hr
  linarith only [h₁,h₂,hxy,hγη,disk_margin hn hr,show 0 < R^(-(1/5:ℝ)) by positivity]

/-- A coordinate polydisk preserves the original heat reservation
parameters. All three complex coordinates may vary independently. -/
theorem disk_gap (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hγη : 4 * R^(-(1/8:ℝ)) ≤ γ*η) {x y : Point 2} {X Y : Fin 3 → ℂ}
    {t : Fin 3} (j k : Fin 3) (hxy : γ*η ≤ y t-x t)
    (hx : ∀ i, ‖X i - (x i:ℂ)‖ ≤ R^(-(1/5:ℝ)))
    (hy : ∀ i, ‖Y i - (y i:ℂ)‖ ≤ R^(-(1/5:ℝ))) :
    Cone.Gap γ η 0 (Y t-X t) (Y j-X j) (Y k-X k) := by
  have ht := disk_time hn hr hγη hxy (hx t) (hy t)
  have hp := (exp_pos _).trans_le hr
  have hi (i : Fin 3) : |(Y i-X i).im| ≤ 2 * R^(-(1/5:ℝ)) := by
    have h₁ := (Complex.abs_im_le_norm _).trans (hx i)
    have h₂ := (Complex.abs_im_le_norm _).trans (hy i)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h₁ h₂
    rw [Complex.sub_im, two_mul]
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  constructor
  all_goals
    simp only [Cone.time,Cone.space,Complex.zero_re,Complex.zero_im,Complex.ofReal_zero,
      Complex.cos_zero,Complex.sin_zero,mul_one,mul_zero,add_zero,sub_zero,abs_zero,neg_zero,exp_zero]
    linarith only [ht,hi j,hi k,disk_margin hn hr,hγη,show 0 < R^(-(1/5:ℝ)) by positivity]

theorem ordered_disk_gap (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hγη : 4 * R^(-(1/8:ℝ)) ≤ γ*η) {m : ℕ} {x : Config 2 m} {t : Fin 3}
    (hx : Separated t (γ*η) x)
    {Z : Fin m × Fin 3 → ℂ}
    (hz : ∀ i, ‖Z i - (x i.1 i.2:ℂ)‖ ≤ R^(-(1/5:ℝ)))
    {u v : Fin m} (huv : x u t < x v t) (j k : Fin 3) :
    Cone.Gap γ η 0 (Z (v,t)-Z (u,t)) (Z (v,j)-Z (u,j)) (Z (v,k)-Z (u,k)) := by
  have hne : v ≠ u := by intro he; rw [he] at huv; exact huv.false
  have h := hx v u hne
  rw [abs_of_pos (sub_pos.mpr huv)] at h
  exact disk_gap hn hr hγη (X := fun i => Z (u,i)) (Y := fun i => Z (v,i))
    (x := x u) (y := x v) j k h (fun i => hz (u,i)) (fun i => hz (v,i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
