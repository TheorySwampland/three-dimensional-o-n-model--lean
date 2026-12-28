module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Interval

/-! # Real shear curves inside the interpolation range -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation
open Shear (slide Regular)
open Grid (turn)

variable {t j : Fin 3} {N R a : ℝ} {n : ℕ} {x : Config 2 n}

theorem exponential_margin (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) :
    4 * R^(-(1/8:ℝ)) ≤ exp (-(2*N^6)) := by
  have hp := (exp_pos _).trans_le hr
  have hn' : 1 ≤ N := by linarith only [hn]
  have ht : 2000*N^6 ≤ log R := by
    have h₁ := (le_log_iff_exp_le hp).mpr hr
    have h₂ := pow_le_pow_right₀ hn' (by decide : 7 ≤ 200)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hn (pow_nonneg (zero_le_one.trans hn') 6)]
  rw [rpow_def_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ exp 4 by linarith only [add_one_le_exp 4])
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [ht,one_le_pow₀ (n:=6) hn']

theorem moved_lower (h : t ≠ j)
    (hx : Separated t (exp (-(N^6))) x) (s : ℝ) :
    Separated t (exp (-(2*N^6))) (slide t j s ∘ x) := by
  intro i k hik
  rw [Function.comp_apply,Function.comp_apply, Shear.slide_first h,Shear.slide_first h]
  refine le_trans (exp_le_exp.mpr ?_) (hx i k hik)
  linarith only [show 0 ≤ N^6 by positivity]

theorem turned_lower (h : t ≠ j) (hn : 2000 ≤ N)
    (θ : ℝ) (hx : Separated t (exp (-(N^6))) x)
    (ha : Regular t j (N^3)⁻¹ (Shear.rotate h θ x)) (hs : a ∈ Set.Icc (0:ℝ) 1) :
    Separated t (exp (-(2*N^6)))
      (Shear.rotate h θ (slide t j ((N^4)⁻¹ * a) ∘ x)) := by
  have hs' : ‖(a:ℂ)‖ < 4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    linarith only [hs.2]
  let z := Shear.rotate h θ (slide t j ((N^4)⁻¹ * a) ∘ x)
  have step (i k : Fin n) (hik : i ≠ k) (he : Shear.rotate h θ x k t ≤ Shear.rotate h θ x i t) :
      exp (-(2*N^6)) ≤ z i t - z k t := by
    have hb := ha i k
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at hb
    simp only [Shear.rotate, Function.comp_apply, ← Grid.turn_sub, Shear.projection_turn] at hb
    have h₁ := (turned_gap h hn hs' θ (Shear.gap_of_separated j hx i k hik) hb).1
    simp only [Pi.sub_apply, ← Complex.ofReal_mul, turned_moved_real, Complex.sub_re,
      Complex.ofReal_re] at h₁
    exact h₁
  intro i k hik
  rcases le_total (Shear.rotate h θ x k t) (Shear.rotate h θ x i t) with he | he
  · exact (step i k hik he).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (step k i hik.symm he).trans (le_abs_self _)

theorem moved_separated (h : t ≠ j) (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hx : Separated t (exp (-(N^6))) x) (s : ℝ) :
    Separated t (4*R^(-(1/8:ℝ))) (slide t j s ∘ x) :=
  fun i k hik => (exponential_margin hn hr).trans (moved_lower h hx s i k hik)

theorem turned_separated (h : t ≠ j) (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (θ : ℝ) (hx : Separated t (exp (-(N^6))) x)
    (ha : Regular t j (N^3)⁻¹ (Shear.rotate h θ x)) (hs : a ∈ Set.Icc (0:ℝ) 1) :
    Separated t (4*R^(-(1/8:ℝ)))
      (Shear.rotate h θ (slide t j ((N^4)⁻¹ * a) ∘ x)) :=
  fun i k hik => (exponential_margin hn hr).trans (turned_lower h hn θ hx ha hs i k hik)

/-- Both shear estimates can use the same interval test at zero angle. -/
theorem cone_of_gap {γ η : ℝ} {T : Fin 3 → ℂ} {k : Fin 3} (ht : k ≠ t) (hj : k ≠ j)
    (hγη : γ*η/4 ≤ exp (-(2*N^6)))
    (hT : exp (-(2*N^6)) ≤ (T t).re ∧ |(T j).im| ≤ (T t).re / 2 ∧
      ∀ i : Fin 3, i ≠ t → i ≠ j → (T i).im = 0) :
    Cone.Gap γ η 0 (T t) (T j) (T k) := by
  have hp := (exp_pos _).trans_le hT.1
  constructor
  all_goals
    simp only [Cone.time, Cone.space, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero,
      Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, add_zero, sub_zero,
      abs_zero, neg_zero, exp_zero, hT.2.2 _ ht hj]
  · exact hT.2.1
  · positivity
  · exact hγη.trans hT.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
