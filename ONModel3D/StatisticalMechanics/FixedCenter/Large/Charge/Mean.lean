module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Compare
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Spin
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The geometric mean of a turn and its mirror image,
continuity/smooth-charge.md, lines 41–81. In a pair of anticommuting complex
structures the mean only keeps the first one, at a smaller imaginary angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {B : Type*} [Fintype B]

/-- The operator norm of the transfer of a layer, with a turn at each site and
a real potential inside the layer. -/
def level (β : ℝ) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) : ℝ :=
  top (prior B N) (transfer V (expKernel (exponent β T fun x => (t x : ℂ))))

theorem gram_wave_real {β : ℝ} (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) :
    gram (wave β T fun x => (t x : ℂ)) (wave β T fun x => (t x : ℂ)) =
      exponent β T fun x => (t x : ℂ) := by
  rw [gram_wave_self hβ]
  simp only [Complex.ofReal_re]

theorem level_nonneg (β : ℝ) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    0 ≤ level β T t V := top_nonneg _

namespace Pair

variable (P : Pair N)

/-- The angle which remains in the first structure. -/
def height (μ φ : ℝ) : ℝ := Real.arsinh (Real.sinh μ * Real.sin φ)

def reduced (μ φ : ℝ) : ℝ := Real.arsinh (Real.sinh μ * Real.cos φ / Real.cosh (height μ φ))

theorem sinh_height (μ φ : ℝ) : Real.sinh (height μ φ) = Real.sinh μ * Real.sin φ :=
  Real.sinh_arsinh _

theorem sinh_reduced (μ φ : ℝ) :
    Real.sinh (reduced μ φ) * Real.cosh (height μ φ) = Real.sinh μ * Real.cos φ := by
  rw [reduced, Real.sinh_arsinh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']

theorem cosh_reduced (μ φ : ℝ) :
    Real.cosh (reduced μ φ) * Real.cosh (height μ φ) = Real.cosh μ := by
  refine (sq_eq_sq₀ (by positivity) (Real.cosh_pos _).le).mp ?_
  rw [mul_pow, Real.cosh_sq (reduced μ φ), add_mul, ← mul_pow, sinh_reduced, one_mul,
    Real.cosh_sq (height μ φ), sinh_height, Real.cosh_sq μ, mul_pow, mul_pow]
  linear_combination Real.sinh μ^2 * Real.cos_sq_add_sin_sq φ

/-- The features of one factor of the mean. -/
def meanFeature (β : ℝ) (σ : ℝ) (μ φ : B → ℝ) : B × Fin N → C(B → Spin N, ℂ) :=
  feature β
    (fun x => ![1, -((Real.cosh (reduced (μ x) (φ x) / 2) * Real.cosh (height (μ x) (φ x) / 2) : ℝ) : ℂ),
      -((σ * (Real.sinh (reduced (μ x) (φ x) / 2) * Real.sinh (height (μ x) (φ x) / 2)) : ℝ) : ℂ),
      -Complex.I * ((Real.sinh (reduced (μ x) (φ x) / 2) * Real.cosh (height (μ x) (φ x) / 2) : ℝ) : ℂ),
      -Complex.I * ((σ * (Real.cosh (reduced (μ x) (φ x) / 2) *
        Real.sinh (height (μ x) (φ x) / 2)) : ℝ) : ℂ)])
    (fun _ => ![ContinuousLinearMap.id ℝ _ + P.first.op.comp P.first.op,
      P.first.op.comp P.first.op, P.second.op.comp P.first.op, P.first.op, P.second.op])

section Inner

variable (a b : SpinSpace N)

theorem inner_second_second : ⟪P.second.op a, P.second.op b⟫_ℝ = ⟪P.first.op a, P.first.op b⟫_ℝ := by
  rw [P.second.skew, P.first.skew, P.square]

theorem inner_first_second :
    ⟪P.first.op a, P.second.op b⟫_ℝ = ⟪a, P.second.op (P.first.op b)⟫_ℝ := by
  rw [P.first.skew, P.anti, inner_neg_right]

theorem inner_second_first :
    ⟪P.second.op a, P.first.op b⟫_ℝ = -⟪a, P.second.op (P.first.op b)⟫_ℝ := P.second.skew _ _

theorem second_square (x : SpinSpace N) :
    P.second.op (P.first.op (P.first.op x)) = -P.second.op x := by
  rw [← P.square, P.second.cube]

theorem first_second_first (x : SpinSpace N) :
    P.first.op (P.second.op (P.first.op x)) = P.second.op x := by
  rw [← neg_neg (P.first.op (P.second.op (P.first.op x))), ← P.anti, second_square, neg_neg]

end Inner

theorem gram_mean {β : ℝ} (hβ : 0 ≤ β) (σ τ : ℝ) (μ φ : B → ℝ) (s t : B → Spin N) :
    gram (P.meanFeature β σ μ φ) (P.meanFeature β τ μ φ) (s, t) =
      β * ∑ x, ((⟪(s x).val, (t x).val⟫_ℝ : ℂ) +
        ((((Real.cosh (height (μ x) (φ x) / 2))^2 + σ * τ * (Real.sinh (height (μ x) (φ x) / 2))^2) *
          Real.cosh (reduced (μ x) (φ x)) - 1 : ℝ) : ℂ) *
          (⟪P.first.op (s x).val, P.first.op (t x).val⟫_ℝ : ℂ) -
        Complex.I * ((((Real.cosh (height (μ x) (φ x) / 2))^2 +
          σ * τ * (Real.sinh (height (μ x) (φ x) / 2))^2) *
          Real.sinh (reduced (μ x) (φ x)) : ℝ) : ℂ) * (⟪(s x).val, P.first.op (t x).val⟫_ℝ : ℂ) -
        Complex.I * (((σ + τ) * Real.cosh (height (μ x) (φ x) / 2) *
          Real.sinh (height (μ x) (φ x) / 2) : ℝ) : ℂ) * (⟪(s x).val, P.second.op (t x).val⟫_ℝ : ℂ)) := by
  rw [meanFeature, meanFeature, gram_feature hβ]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let I := P.first
  let K := P.second
  let a := (s x).val
  let b := (t x).val
  let C := Real.cosh (reduced (μ x) (φ x) / 2)
  let S := Real.sinh (reduced (μ x) (φ x) / 2)
  let c := Real.cosh (height (μ x) (φ x) / 2)
  let d := Real.sinh (height (μ x) (φ x) / 2)
  have hC : Real.cosh (reduced (μ x) (φ x)) = C^2 + S^2 := by
    rw [← Real.cosh_two_mul]
    congr 1
    ring
  have hS : Real.sinh (reduced (μ x) (φ x)) = 2 * S * C := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  have hCS : C^2 = S^2 + 1 := Real.cosh_sq _
  let b0 := ⟪I.op a, I.op b⟫_ℝ
  let b1 := ⟪a, I.op b⟫_ℝ
  let b2 := ⟪a, K.op b⟫_ℝ
  let b3 := ⟪a, K.op (I.op b)⟫_ℝ
  have h00 : ⟪a + I.op (I.op a), b + I.op (I.op b)⟫_ℝ = ⟪a, b⟫_ℝ - b0 := by
    rw [inner_add_left, inner_add_right, inner_add_right, I.inner_square_square, I.skew, I.skew]
    unfold b0
    rw [I.inner_op_op a b]
    ring
  have h01 : ⟪a + I.op (I.op a), I.op (I.op b)⟫_ℝ = 0 := by
    rw [inner_add_left, I.inner_square_square, I.inner_op_op]
    ring
  have h02 : ⟪a + I.op (I.op a), K.op (I.op b)⟫_ℝ = 0 := by
    rw [inner_add_left, I.skew, I.skew, P.first_second_first, P.anti]
    simp only [inner_neg_right]
    ring
  have h03 : ⟪a + I.op (I.op a), I.op b⟫_ℝ = 0 := by
    rw [inner_add_left, I.inner_square_op]
    ring
  have h04 : ⟪a + I.op (I.op a), K.op b⟫_ℝ = 0 := by
    rw [inner_add_left, I.skew, I.skew, ← P.square, K.cube, inner_neg_right]
    ring
  have h10 : ⟪I.op (I.op a), b + I.op (I.op b)⟫_ℝ = 0 := by
    rw [inner_add_right, I.inner_square_square, I.skew]
    ring
  have h20 : ⟪K.op (I.op a), b + I.op (I.op b)⟫_ℝ = 0 := by
    rw [inner_add_right, K.skew, I.skew, K.skew, I.skew, ← P.square, K.cube, map_neg, inner_neg_right]
    ring
  have h30 : ⟪I.op a, b + I.op (I.op b)⟫_ℝ = 0 := by
    rw [inner_add_right, I.inner_op_square, I.skew]
    ring
  have h40 : ⟪K.op a, b + I.op (I.op b)⟫_ℝ = 0 := by
    rw [inner_add_right, K.skew, K.skew, P.second_square, inner_neg_right]
    ring
  have h11 : ⟪I.op (I.op a), I.op (I.op b)⟫_ℝ = b0 := I.inner_square_square a b
  have h12 : ⟪I.op (I.op a), K.op (I.op b)⟫_ℝ = -b3 := by
    rw [I.skew, P.first_second_first, P.inner_first_second]
  have h13 : ⟪I.op (I.op a), I.op b⟫_ℝ = -b1 := I.inner_square_op a b
  have h14 : ⟪I.op (I.op a), K.op b⟫_ℝ = -b2 := by
    rw [P.inner_first_second, I.skew, P.first_second_first]
  have h21 : ⟪K.op (I.op a), I.op (I.op b)⟫_ℝ = b3 := by
    rw [P.inner_second_first, P.second_square, inner_neg_right, neg_neg, P.inner_first_second]
  have h22 : ⟪K.op (I.op a), K.op (I.op b)⟫_ℝ = b0 := by
    rw [P.inner_second_second, I.inner_square_square]
  have h23 : ⟪K.op (I.op a), I.op b⟫_ℝ = b2 := by
    rw [P.inner_second_first, I.skew, P.first_second_first, neg_neg]
  have h24 : ⟪K.op (I.op a), K.op b⟫_ℝ = -b1 := by
    rw [P.inner_second_second, I.inner_square_op]
  have h31 : ⟪I.op a, I.op (I.op b)⟫_ℝ = b1 := I.inner_op_square a b
  have h32 : ⟪I.op a, K.op (I.op b)⟫_ℝ = -b2 := by
    rw [P.inner_first_second, P.second_square, inner_neg_right]
  have h34 : ⟪I.op a, K.op b⟫_ℝ = b3 := P.inner_first_second a b
  have h41 : ⟪K.op a, I.op (I.op b)⟫_ℝ = b2 := by
    rw [K.skew, P.second_square, inner_neg_right, neg_neg]
  have h42 : ⟪K.op a, K.op (I.op b)⟫_ℝ = b1 := by
    rw [P.inner_second_second, I.inner_op_square]
  have h43 : ⟪K.op a, I.op b⟫_ℝ = -b3 := P.inner_second_first a b
  have h44 : ⟪K.op a, K.op b⟫_ℝ = b0 := P.inner_second_second a b
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_one, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  change 1 * 1 * ((⟪a + I.op (I.op a), b + I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
      1 * _ * ((⟪a + I.op (I.op a), I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
      1 * _ * ((⟪a + I.op (I.op a), K.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
      1 * _ * ((⟪a + I.op (I.op a), I.op b⟫_ℝ : ℝ) : ℂ) +
      1 * _ * ((⟪a + I.op (I.op a), K.op b⟫_ℝ : ℝ) : ℂ) +
      (_ * ((⟪I.op (I.op a), b + I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪I.op (I.op a), I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪I.op (I.op a), K.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪I.op (I.op a), I.op b⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪I.op (I.op a), K.op b⟫_ℝ : ℝ) : ℂ)) +
      (_ * ((⟪K.op (I.op a), b + I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op (I.op a), I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op (I.op a), K.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op (I.op a), I.op b⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op (I.op a), K.op b⟫_ℝ : ℝ) : ℂ)) +
      (_ * ((⟪I.op a, b + I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪I.op a, I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪I.op a, K.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((b0 : ℝ) : ℂ) + _ * ((⟪I.op a, K.op b⟫_ℝ : ℝ) : ℂ)) +
      (_ * ((⟪K.op a, b + I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op a, I.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op a, K.op (I.op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op a, I.op b⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪K.op a, K.op b⟫_ℝ : ℝ) : ℂ)) = _
  rw [h00, h01, h02, h03, h04, h10, h20, h30, h40, h11, h12, h13, h14, h21, h22, h23, h24, h31,
    h32, h34, h41, h42, h43, h44, hC, hS]
  change _ = ((⟪a, b⟫_ℝ : ℝ) : ℂ) + (((c^2 + σ * τ * d^2) * (C^2 + S^2) - 1 : ℝ) : ℂ) * (b0 : ℂ) -
    Complex.I * (((c^2 + σ * τ * d^2) * (2 * S * C) : ℝ) : ℂ) * (b1 : ℂ) -
    Complex.I * (((σ + τ) * c * d : ℝ) : ℂ) * (b2 : ℂ)
  have hCS' : (C : ℂ)^2 = (S : ℂ)^2 + 1 := by exact_mod_cast hCS
  rw [show Real.cosh (reduced (μ x) (φ x) / 2) = C from rfl,
    show Real.sinh (reduced (μ x) (φ x) / 2) = S from rfl,
    show Real.cosh (height (μ x) (φ x) / 2) = c from rfl,
    show Real.sinh (height (μ x) (φ x) / 2) = d from rfl]
  push_cast
  linear_combination (exp := 1)
    (-(c:ℂ)^2 * S^2 * b0 - σ * τ * d^2 * C^2 * b0 - τ * c * d * C * S * b3 + σ * c * d * C * S * b3) *
      Complex.I_mul_I - Complex.I * (σ + τ) * c * d * b2 * hCS'

theorem mix_inner_op (φ : ℝ) (a b : SpinSpace N) :
    ⟪(P.mix φ).op a, (P.mix φ).op b⟫_ℝ = ⟪P.first.op a, P.first.op b⟫_ℝ := by
  rw [P.mix_apply, P.mix_apply, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, P.inner_second_second,
    P.inner_first_second, P.inner_second_first]
  linear_combination ⟪P.first.op a, P.first.op b⟫_ℝ * Real.cos_sq_add_sin_sq φ

theorem gram_mean_self {β : ℝ} (hβ : 0 ≤ β) {σ : ℝ} (hσ : σ * σ = 1) (hs : ∀ y, Real.sin (σ * y) = σ * Real.sin y)
    (hc : ∀ y, Real.cos (σ * y) = Real.cos y) (μ φ : B → ℝ) :
    gram (P.meanFeature β σ μ φ) (P.meanFeature β σ μ φ) =
      exponent β (fun x => P.mix (σ * φ x)) fun x => (μ x : ℂ) := by
  ext p
  rw [show p = (p.1, p.2) from rfl, P.gram_mean hβ, exponent_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : (Real.cosh (height (μ x) (φ x) / 2))^2 + σ * σ * (Real.sinh (height (μ x) (φ x) / 2))^2 =
      Real.cosh (height (μ x) (φ x)) := by
    rw [hσ, one_mul, ← Real.cosh_two_mul]
    congr 1
    ring
  have h3 : (σ + σ) * Real.cosh (height (μ x) (φ x) / 2) * Real.sinh (height (μ x) (φ x) / 2) =
      Real.sinh (μ x) * Real.sin (σ * φ x) := by
    rw [hs, mul_left_comm (Real.sinh (μ x)), ← sinh_height]
    have : Real.sinh (height (μ x) (φ x)) = 2 * Real.sinh (height (μ x) (φ x) / 2) *
        Real.cosh (height (μ x) (φ x) / 2) := by
      rw [← Real.sinh_two_mul]
      congr 1
      ring
    rw [this]
    ring
  rw [h2, h3, mul_comm (Real.cosh (height _ _)), cosh_reduced, mul_comm (Real.cosh (height _ _)),
    sinh_reduced, Turn.link, mix_inner_op, mix_apply, inner_add_right, inner_smul_right,
    inner_smul_right, hc, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

theorem gram_mean_mixed {β : ℝ} (hβ : 0 ≤ β) (μ φ : B → ℝ) :
    gram (P.meanFeature β 1 μ φ) (P.meanFeature β (-1) μ φ) =
      exponent β (fun _ => P.first) fun x => (reduced (μ x) (φ x) : ℂ) := by
  ext p
  rw [show p = (p.1, p.2) from rfl, P.gram_mean hβ, exponent_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : (Real.cosh (height (μ x) (φ x) / 2))^2 + 1 * -1 * (Real.sinh (height (μ x) (φ x) / 2))^2 =
      1 := by
    rw [Real.cosh_sq]
    ring
  rw [h2, Turn.link, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

/-- The first structure at the reduced angle lies below two opposite mixtures. -/
theorem level_reduced_le {β : ℝ} (hβ : 0 ≤ β) (μ φ : B → ℝ) (V : C(B → Spin N, ℝ)) {r : ℝ}
    (hr : 0 ≤ r) (h1 : level β (fun x => P.mix (φ x)) μ V ≤ r)
    (h2 : level β (fun x => P.mix (-φ x)) μ V ≤ r) :
    level β (fun _ => P.first) (fun x => reduced (μ x) (φ x)) V ≤ r := by
  have e1 := P.gram_mean_self hβ (one_mul 1) (fun y => by rw [one_mul, one_mul])
    (fun y => by rw [one_mul]) μ φ
  have e2 := P.gram_mean_self hβ (σ := -1) (by norm_num)
    (fun y => by rw [neg_one_mul, neg_one_mul, Real.sin_neg])
    (fun y => by rw [neg_one_mul, Real.cos_neg]) μ φ
  simp only [one_mul] at e1
  simp only [neg_one_mul] at e2
  unfold level at h1 h2 ⊢
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← P.gram_mean_mixed hβ]
  exact top_mixed_le V _ _ hr h1 h2

theorem abs_reduced_le (μ φ : ℝ) : |reduced μ φ| ≤ |μ| := by
  rw [← Real.cosh_le_cosh, ← cosh_reduced μ φ]
  exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)

theorem reduced_zero (μ : ℝ) : reduced μ 0 = μ := by
  rw [reduced, height, Real.sin_zero, mul_zero, Real.arsinh_zero, Real.cosh_zero, div_one,
    Real.cos_zero, mul_one, Real.arsinh_sinh]

theorem reduced_pi (μ : ℝ) : reduced μ Real.pi = -μ := by
  rw [reduced, height, Real.sin_pi, mul_zero, Real.arsinh_zero, Real.cosh_zero, div_one,
    Real.cos_pi, mul_neg_one, ← Real.sinh_neg, Real.arsinh_sinh]

end Pair

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
