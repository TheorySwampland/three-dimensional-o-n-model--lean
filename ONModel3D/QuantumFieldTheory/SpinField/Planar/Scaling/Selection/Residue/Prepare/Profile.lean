module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Power

/-! Combining lower coefficients by an even power sum. The
exponents record the distance to the leading degree. One prepared
sum gives analytic quotients of every coefficient, at least one
of which is a unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {ι κ X : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

def profile (w : κ → ℕ) (f : κ → X → ℝ) (x : X) : ℝ := ∑ i, (f i x ^ w i)^2

theorem profile_analytic (w : κ → ℕ) {f : κ → X → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    AnalyticAt ℝ (profile w f) 0 := by
  unfold profile
  exact Finset.analyticAt_fun_sum _ fun i _ => ((hf i).pow _).pow _

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem profile_le (w : κ → ℕ) (f : κ → X → ℝ) (x : X) (i : κ) :
    (f i x ^ w i)^2 ≤ profile w f x :=
  Finset.single_le_sum (f := fun j => (f j x ^ w j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem profile_eq_zero {w : κ → ℕ} {f : κ → X → ℝ} {x : X} (hw : ∀ i, w i ≠ 0) :
    profile w f x = 0 ↔ ∀ i, f i x = 0 := by
  constructor
  · intro h i
    have he := (profile_le w f x i).trans_eq h
    exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero (le_antisymm he (sq_nonneg _)))
  intro h
  simp [profile,h,zero_pow,hw]

theorem extract {w d : κ → ℕ} {m : ℕ} {f : κ → (ι → ℝ) → ℝ} {u : (ι → ℝ) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hd : ∀ i, d i * w i = m)
    (a : ι →₀ ℕ) (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hu : AnalyticAt ℝ u 0) (hn : u 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝 0, profile w f x = (mono a x ^ m)^2 * u x) :
    ∃ g : κ → (ι → ℝ) → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
      (∃ i, g i 0 ≠ 0) ∧ ∀ᶠ x in 𝓝 0, ∀ i, f i x = mono a x ^ d i * g i x := by
  have hb (i : κ) : ∀ᶠ x in 𝓝 0,
      (f i x ^ w i)^2 ≤ (mono a x ^ (d i * w i))^2 * u x := by
    rw [hd]
    exact he.mono fun x hx => (profile_le w f x i).trans_eq hx
  choose g hg hq using fun i => power_mul a (hf i) hu (hw i) (d i) (hb i)
  have hg' : ∀ᶠ x in 𝓝 0, ∀ i, f i x = mono a x ^ d i * g i x :=
    eventually_all.mpr fun i => hq i
  have ht : ∀ᶠ x in 𝓝 0, profile w g x = u x := by
    refine dense_eq (profile_analytic _ hg) hu ?_
    filter_upwards [he,hg'] with x hx hy hne
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero m (mono_ne a hne)))
    rw [← hx,profile,profile,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy,mul_pow,← pow_mul (mono a x) (d i),hd,mul_pow]
  refine ⟨g,hg,?_,hg'⟩
  by_contra! hz
  exact hn (ht.self_of_nhds.symm.trans ((profile_eq_zero hw).mpr hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
