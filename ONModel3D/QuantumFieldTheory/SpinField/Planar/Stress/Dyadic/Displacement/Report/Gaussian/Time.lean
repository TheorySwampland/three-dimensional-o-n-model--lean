module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Kernel

/-!
# The real Mehler semigroup and signal attenuation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

variable {f : Table I → ℝ} {A : ℝ}

def gain (t : ℝ) := Real.exp (-t)

def spread (t : ℝ) := Real.sqrt (1 - gain t ^ 2)

theorem gain_pos (t : ℝ) : 0 < gain t := Real.exp_pos _

theorem spread_nonneg (t : ℝ) : 0 ≤ spread t := Real.sqrt_nonneg _

theorem gain_add (t u : ℝ) : gain (t+u) = gain t * gain u := by
  simp only [gain, neg_add, Real.exp_add]

theorem coeff (ht : 0 ≤ t) : gain t ^ 2 + spread t ^ 2 = 1 := by
  have hb : gain t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hs : gain t ^ 2 ≤ 1 := pow_le_one₀ (gain_pos t).le hb
  rw [spread, Real.sq_sqrt (sub_nonneg.mpr hs)]
  ring

theorem coeff_add (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (gain u * spread t)^2 + spread u ^ 2 = spread (t+u) ^ 2 := by
  have hn := coeff (add_nonneg ht hu)
  rw [gain_add] at hn
  rw [mul_pow]
  nlinarith only [hn, coeff hu, congrArg (fun x => gain u^2 * x) (coeff ht)]

theorem combine (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a^2 + b^2 = c^2) (hf : Test f A) :
    (∫ x, ∫ y, f (mix a b x y) ∂law I ∂law I) = ∫ z, f (c • z) ∂law I := by
  rcases hc.eq_or_lt with he|hc'
  · subst c
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb' : b = 0 := by nlinarith [sq_nonneg a]
    subst a b
    have he' (x y : Table I) : mix 0 0 x y = 0 := by
      funext i
      simp [mix]
    simp only [he', zero_smul, integral_const, probReal_univ, one_smul]
  have hn : (a/c)^2+(b/c)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,h,div_self (by positivity)]
  let G (x : Table I) := f (c • x)
  have hG : Test G A := hf.comp (measurable_id.const_smul c)
  have he (x y : Table I) : G (mix (a/c) (b/c) x y) = f (mix a b x y) := by
    apply congrArg f
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mix]
    field_simp
  have hh := rotate (div_nonneg hb hc) hn hG
  simp_rw [he] at hh
  exact hh

def act (t : ℝ) (f : Table I → ℝ) := kernel (gain t) (spread t) f

theorem act_zero (f : Table I → ℝ) : act 0 f = f := by
  funext x
  have he (y : Table I) : mix (gain 0) (spread 0) x y = x := by
    funext i
    simp [mix,spread,gain]
  simp only [act,kernel,he,integral_const,probReal_univ,one_smul]

theorem act_add (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : Test f A) :
    act (t+u) f = act t (act u f) := by
  funext x
  let G (w : Table I) := f (gain (t+u) • x + w)
  have hG : Test G A := hf.comp (measurable_const.add measurable_id)
  have h1 (y z : Table I) :
      G (mix (gain u * spread t) (spread u) y z) =
        f (mix (gain u) (spread u) (mix (gain t) (spread t) x y) z) := by
    apply congrArg f
    funext i
    simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gain_add]
    ring
  have hh := combine (spread_nonneg u) (spread_nonneg _) (coeff_add ht hu) hG
  simp_rw [h1] at hh
  exact hh.symm

def evolution (I : Type) [Fintype I] : Flow.Evolution (law I) where
  act := act
  test _ hf := kernel_test _ _ hf
  zero _ := act_zero _
  add := act_add
  sub _ := kernel_sub _ _
  contract ht := contract (spread_nonneg _) (coeff ht)
  symmetry ht := symmetric (spread_nonneg _) (coeff ht)

def smooth (f : Table I → ℝ) (v : Table I) := ∫ z, f (z+v) ∂law I

theorem attenuation (ht : 0 ≤ t) (hf : Test f A) (v : Table I) :
    smooth ((evolution I).act t f) v = smooth f (gain t • v) := by
  let G (z : Table I) := f (z + gain t • v)
  have hG : Test G A := hf.comp (measurable_id.add measurable_const)
  have he (x y : Table I) :
      G (mix (gain t) (spread t) x y) =
        f (mix (gain t) (spread t) (x+v) y) := by
    apply congrArg f
    funext i
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hh := rotate (spread_nonneg t) (coeff ht) hG
  simp_rw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
