module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Mean
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The norm of a turned layer as a function of the imaginary angles and the
potential: rotations of the sites, joint logarithmic convexity, symmetry and
the bound by the contact energy, continuity/smooth-charge.md, lines 21–39 and
93–123. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {B : Type*} [Fintype B]

/-- Different rotations at the sites of a layer. -/
def rotateLayer (U : B → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : (B → Spin N) ≃ₜ (B → Spin N) :=
  Homeomorph.piCongrRight fun x => rotateSpin (U x)

omit [Fintype B] in
theorem rotateLayer_apply (U : B → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (s : B → Spin N) (x : B) :
    (rotateLayer U s x).val = U x (s x).val := rfl

theorem rotateLayer_preserving (U : B → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    MeasurePreserving (rotateLayer U) (prior B N) (prior B N) :=
  measurePreserving_pi (fun _ : B => sphereLaw N) (fun _ => sphereLaw N)
    (f := fun x => rotateSpin (U x)) fun x => rotateSpin_measurePreserving (U x)

/-- The potential read after rotating the sites. -/
def turnPotential (U : B → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (V : C(B → Spin N, ℝ)) :
    C(B → Spin N, ℝ) := V.comp ⟨rotateLayer U, (rotateLayer U).continuous⟩

omit [Fintype B] in
theorem pull_transfer (U : B → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (V : C(B → Spin N, ℝ))
    (K : C((B → Spin N) × (B → Spin N), ℂ)) :
    pull (rotateLayer U) (transfer V K) = transfer (turnPotential U V) (pull (rotateLayer U) K) :=
  rfl

/-- A mixture is the first structure in rotated spins. -/
theorem level_mix (P : Pair N) (β : ℝ) (φ : B → ℝ) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    level β (fun x => P.mix (φ x)) t V = level β (fun _ => P.first) t
      (turnPotential (fun x => P.axis.rotation (φ x / 2)) V) := by
  unfold level
  rw [← top_pull (rotateLayer fun x => P.axis.rotation (φ x / 2)) (rotateLayer_preserving _)
    (transfer V (expKernel (exponent β (fun x => P.mix (φ x)) fun x => (t x : ℂ)))), pull_transfer]
  congr 2
  ext p
  change Complex.exp (β * ∑ x, (P.mix (φ x)).link (t x) (P.axis.rotate (φ x / 2) (p.1 x).val)
    (P.axis.rotate (φ x / 2) (p.2 x).val)) = Complex.exp (β * ∑ x, P.first.link (t x) (p.1 x).val
      (p.2 x).val)
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.mix_link, Turn.rotate_add, Turn.rotate_add, neg_add_cancel, Turn.rotate_zero,
    Turn.rotate_zero]

/-- Rotations of the sites do not change the norm at zero angle. -/
theorem level_zero_turn (β : ℝ) (T : B → Turn N) (U : B → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (V : C(B → Spin N, ℝ)) : level β T 0 (turnPotential U V) = level β T 0 V := by
  unfold level
  rw [← top_pull (rotateLayer U) (rotateLayer_preserving U)
    (transfer V (expKernel (exponent β T fun x => (((0 : B → ℝ) x : ℝ) : ℂ)))), pull_transfer]
  congr 2
  ext p
  change Complex.exp (β * ∑ x, (T x).link ((0 : ℝ) : ℂ) (p.1 x).val (p.2 x).val) =
    Complex.exp (β * ∑ x, (T x).link ((0 : ℝ) : ℂ) (U x (p.1 x).val) (U x (p.2 x).val))
  simp only [Complex.ofReal_zero, Turn.link_zero, LinearIsometryEquiv.inner_map_map]

theorem level_zero_congr (β : ℝ) (S T : B → Turn N) (V : C(B → Spin N, ℝ)) :
    level β S 0 V = level β T 0 V := by
  unfold level
  congr 3
  ext p
  change β * ∑ x, (S x).link ((0 : ℝ) : ℂ) (p.1 x).val (p.2 x).val =
    β * ∑ x, (T x).link ((0 : ℝ) : ℂ) (p.1 x).val (p.2 x).val
  simp only [Complex.ofReal_zero, Turn.link_zero]

theorem level_potential_le {β : ℝ} (T : B → Turn N) (t : B → ℝ) {V W : C(B → Spin N, ℝ)} {c : ℝ}
    (h : ∀ s, V s ≤ W s + c) : level β T t V ≤ Real.exp c * level β T t W :=
  top_potential_le h _

/-- The holomorphic family along a segment of angles. -/
theorem segment_family {β : ℝ} (hβ : 0 ≤ β) (T : B → Turn N) (t u : B → ℝ) :
    Family fun z : ℂ => wave β T fun x => (t x : ℂ) + z * (u x : ℂ) := by
  have hc (z : ℂ) : (fun x => (t x : ℂ) + conj z * (u x : ℂ)) =
      fun x => conj ((t x : ℂ) + z * (u x : ℂ)) := by
    funext x
    simp only [map_add, map_mul, Complex.conj_ofReal]
  constructor
  · simp only [hc, gram_wave_conj hβ]
    let b (x : B) : C((B → Spin N) × (B → Spin N), ℂ) :=
      ⟨fun p => ((⟪(T x).op (p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ), by fun_prop⟩
    let d (x : B) : C((B → Spin N) × (B → Spin N), ℂ) :=
      ⟨fun p => ((⟪(p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ), by fun_prop⟩
    have he : (fun z : ℂ => exponent β T fun x => (t x : ℂ) + z * (u x : ℂ)) = fun z =>
        exponent β T 0 + ∑ x, ((β * (Complex.cosh ((t x : ℂ) + z * (u x : ℂ)) - 1)) • b x +
          (-(β * (Complex.I * Complex.sinh ((t x : ℂ) + z * (u x : ℂ))))) • d x) := by
      funext z
      ext p
      rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
      change β * ∑ x, (T x).link _ (p.1 x).val (p.2 x).val =
        β * ∑ x, (T x).link 0 (p.1 x).val (p.2 x).val + ∑ x, (_ * _ + _ * _)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Turn.link_zero, Turn.link]
      change _ = _ + (_ * ((⟪(T x).op (p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪(p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ))
      ring
    rw [he]
    have hl (x : B) : Differentiable ℂ fun z : ℂ => (t x : ℂ) + z * (u x : ℂ) := by fun_prop
    refine (differentiable_const _).add (Differentiable.fun_sum fun x _ => ?_)
    have h1 : Differentiable ℂ fun z : ℂ => β * (Complex.cosh ((t x : ℂ) + z * (u x : ℂ)) - 1) :=
      (((Complex.differentiable_cosh.comp (hl x)).sub_const 1).const_mul _)
    have h2 : Differentiable ℂ fun z : ℂ =>
        -(β * (Complex.I * Complex.sinh ((t x : ℂ) + z * (u x : ℂ)))) :=
      (((Complex.differentiable_sinh.comp (hl x)).const_mul _).const_mul _).neg
    exact (h1.smul_const (b x)).add (h2.smul_const (d x))
  · intro z
    have hr (w : ℂ) : (fun x => (((t x : ℂ) + w * (u x : ℂ)).re : ℂ)) =
        fun x => (t x : ℂ) + (w.re : ℂ) * (u x : ℂ) := by
      funext x
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]
      push_cast
      rfl
    rw [gram_wave_self hβ, gram_wave_self hβ, hr, hr, Complex.ofReal_re]

/-- Joint logarithmic convexity in the angles and the potential. -/
theorem level_convex {β : ℝ} (hβ : 0 ≤ β) (T : B → Turn N) (t u : B → ℝ) (V W : C(B → Spin N, ℝ))
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    level β T (fun b => t b + x * u b) (V + x • W) ≤
      (level β T t V)^(1-x) * (level β T (fun b => t b + u b) (V + W))^x := by
  have h := (segment_family hβ T t u).top_le (μ := prior B N) V W h0 h1
  have he (w : ℂ) : gram (wave β T fun x => (t x : ℂ) + (w.re : ℂ) * (u x : ℂ))
      (wave β T fun x => (t x : ℂ) + (w.re : ℂ) * (u x : ℂ)) =
      exponent β T fun x => ((t x + w.re * u x : ℝ) : ℂ) := by
    have hh : (fun x => (t x : ℂ) + (w.re : ℂ) * (u x : ℂ)) =
        fun x => ((t x + w.re * u x : ℝ) : ℂ) := by
      funext x
      push_cast
      rfl
    rw [hh, gram_wave_real hβ]
  have e0 := he 0
  have e1 := he 1
  have ex := he (x : ℂ)
  simp only [Complex.zero_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_zero,
    Complex.ofReal_one, zero_mul, one_mul, add_zero] at e0 e1 ex
  simp only [zero_mul, one_mul, add_zero] at h
  rw [e0, e1, ex] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
