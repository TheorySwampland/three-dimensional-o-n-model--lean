module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Load

/-! The Rayleigh comparison in the presence of two sources of opposite planar charge,
plateau/row.md. After a quarter turn of the plane the sources become a real base
point, so the comparison holds for all labels of one sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open StatisticalMechanics.LeeYang (signal signal_add signal_smul Axis)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels rotateAll value_rotate labels_rotate ray rays ray_causal rays_causal
  signal_plus signal_minus tags_rays admits_exchange)
open FixedCenter.Large.Charge
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading rayleigh_causal factors)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {p q a b : I → ℝ} {P M : List (I → ℝ)}

/-- The base point of the two sources. -/
def base (i j : Fin N) (p q : I → ℝ) : Axis I N → ℝ := ray i j (-1) q + (-1 : ℝ) • ray i j 1 p

theorem signal_base (hij : i ≠ j) (p q : I → ℝ) (σ : I → Spin N) :
    signal i (base i j p q) σ = Complex.I * value i j p σ - Complex.I * conj (value i j q σ) := by
  rw [base, signal_add, signal_smul, signal_plus hij, signal_minus hij]
  push_cast
  ring

theorem exp_half : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

theorem reading_load (hij : i ≠ j) (p q : I → ℝ) (P M : List (I → ℝ)) :
    reading (exchange u v J) i [] (base i j p q) (rays i j P M) =
      (-1) ^ P.length * load u v J i j p q P M := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hr := cmean_rotate (u := u) (v := v) (J := J)
    (((plane hij).single i).turn.rotation (Real.pi / 2)) (continuous_loaded i j p q P M)
  have he : Complex.exp ((((P.length : ℝ) - M.length) * (Real.pi / 2) : ℝ) * Complex.I) =
      Complex.I ^ P.length * (-Complex.I) ^ M.length := by
    rw [show ((((P.length : ℝ) - M.length) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I =
      P.length * ((Real.pi / 2 : ℝ) * Complex.I) + M.length * (-((Real.pi / 2 : ℝ) * Complex.I)) by
        push_cast; ring, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul, Complex.exp_neg,
      exp_half, Complex.inv_I]
  have hf (σ : I → Spin N) : factors i [] σ * tags i (rays i j P M) σ *
      Complex.exp (signal i (base i j p q) σ) = (-1) ^ P.length *
        loaded i j p q P M (rotateAll (((plane hij).single i).turn.rotation (Real.pi / 2)) σ) := by
    rw [show factors i [] σ = 1 from rfl, one_mul, tags_rays hij, signal_base hij, loaded,
      labels_rotate, value_rotate, value_rotate, exp_half, Multiset.coe_card, Multiset.coe_card, he,
      map_mul, Complex.conj_I, pow_add, neg_pow Complex.I P.length]
    ring_nf
  have hc : Continuous fun σ : I → Spin N => factors i [] σ * tags i (rays i j P M) σ *
      Complex.exp (signal i (base i j p q) σ) :=
    ((QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.continuous_factors i []).mul
      (QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.continuous_tags i _)).mul
        (Complex.continuous_exp.comp (LeeYang.continuous_signal i _))
  rw [reading, ← cmean_re hH hc]
  simp only [hf]
  rw [cmean_const_mul, hr, load, show ((-1 : ℂ)) ^ P.length = (((-1) ^ P.length : ℝ) : ℂ) by
    push_cast; rfl, Complex.re_ofReal_mul]

variable [Nonempty I]

/-- Two positive labels in the presence of the sources and of other labels. -/
theorem load_rayleigh (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (p q : I → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    load u v J i j p q (a :: b :: P) M * load u v J i j p q P M ≤
      load u v J i j p q (b :: P) M * load u v J i j p q (a :: P) M := by
  have h := rayleigh_causal (admits_exchange (N := N) i u v hJ) (v := base i j p q) (l := [])
    (k := rays i j P M) (by simp [base, ray, LeeYang.beam]) (ray_causal hij ha (s := 1) (by simp))
    (ray_causal hij hb (s := 1) (by simp)) (by simp) (rays_causal hij hP hM)
  have e1 : ray i j 1 a :: ray i j 1 b :: rays i j P M = rays i j (a :: b :: P) M := rfl
  have e2 : ray i j 1 b :: rays i j P M = rays i j (b :: P) M := rfl
  have e3 : ray i j 1 a :: rays i j P M = rays i j (a :: P) M := rfl
  rw [e1, e2, e3, reading_load hij, reading_load hij, reading_load hij, reading_load hij] at h
  have hs : ((-1 : ℝ) ^ P.length) * (-1) ^ P.length = 1 := by
    rw [← mul_pow]; simp
  simp only [List.length_cons, pow_succ] at h
  have h1 : ∀ x y : ℝ, (-1) ^ P.length * -1 * -1 * x * ((-1) ^ P.length * y) = x * y := fun x y => by
    linear_combination x * y * hs
  have h2 : ∀ x y : ℝ, (-1) ^ P.length * -1 * x * ((-1) ^ P.length * -1 * y) = x * y := fun x y => by
    linear_combination x * y * hs
  rwa [h1, h2] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
