module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Cancel

/-! Real division estimated by an even power. The exponent used
to homogenize the lower coefficients can be removed again after
extracting their common coordinate factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Finsupp
open scoped Topology

variable {ι : Type} [Fintype ι] {f u : (ι → ℝ) → ℝ}

theorem mono_smul (d : ℕ) (a : ι →₀ ℕ) (x : ι → ℝ) :
    mono (d • a) x = (mono a x)^d := by
  induction d with
  | zero => simp [mono]
  | succ d ih => rw [succ_nsmul,mono_add,ih,pow_succ]

theorem power (a : ι →₀ ℕ) (hf : AnalyticAt ℝ f 0) (hu : AnalyticAt ℝ u 0)
    {n : ℕ} (hn : n ≠ 0) (he : ∀ᶠ x in 𝓝 0, (f x ^ n)^2 ≤ (mono a x ^ n)^2 * u x) :
    ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝 0] fun x => mono a x * g x := by
  classical
  induction a using mono_induction generalizing f with
  | zero => exact ⟨f,hf,Eventually.of_forall fun x => by simp [mono]⟩
  | step a i ih =>
    have hv : Vanishes i f := by
      filter_upwards [he] with x hx hi
      rw [mono_add,mono_single,hi,mul_zero,zero_pow hn,zero_pow (by decide : 2 ≠ 0),zero_mul] at hx
      exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero (le_antisymm hx (sq_nonneg _)))
    obtain ⟨p,hp,hd⟩ := divide hf hv
    have h : ∀ᶠ x in 𝓝 0, (p x ^ n)^2 ≤ (mono a x ^ n)^2 * u x := by
      refine dense_le ((hp.pow n).pow 2) ((((mono_analytic a).pow n).pow 2).mul hu) ?_
      filter_upwards [he,hd] with x hx hy ht
      rw [hy,mono_add,mono_single,mul_comm (mono a x),mul_pow,mul_pow,mul_pow,mul_pow,
        mul_assoc] at hx
      exact le_of_mul_le_mul_left hx (sq_pos_of_ne_zero (pow_ne_zero _ (ht i)))
    obtain ⟨g,hg,he'⟩ := ih hp h
    refine ⟨g,hg,?_⟩
    filter_upwards [hd,he'] with x hx hy
    rw [hx,hy,mono_add,mono_single,mul_comm (mono a x) (x i),mul_assoc]

theorem power_mul (a : ι →₀ ℕ) (hf : AnalyticAt ℝ f 0) (hu : AnalyticAt ℝ u 0)
    {n : ℕ} (hn : n ≠ 0) (d : ℕ)
    (he : ∀ᶠ x in 𝓝 0, (f x ^ n)^2 ≤ (mono a x ^ (d*n))^2 * u x) :
    ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝 0] fun x => mono a x ^ d * g x := by
  have he' : ∀ᶠ x in 𝓝 0, (f x ^ n)^2 ≤ (mono (d • a) x ^ n)^2 * u x := by
    simpa only [mono_smul,pow_mul] using he
  simpa only [mono_smul] using power _ hf hu hn he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
