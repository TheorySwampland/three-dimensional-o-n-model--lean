module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Interpolate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Pair
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Layers of spins and the kernels between two layers. The plane rotations
may depend on the site and on a complex parameter, continuity/smooth-charge.md,
lines 21–39. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {B : Type*} [Fintype B]

/-- A complex combination of real operators applied to one spin of a layer. -/
def feature (β : ℝ) {m : ℕ} (γ : B → Fin m → ℂ)
    (O : B → Fin m → SpinSpace N →L[ℝ] SpinSpace N) (e : B × Fin N) : C(B → Spin N, ℂ) :=
  ⟨fun s => (Real.sqrt β : ℂ) * ∑ k, γ e.1 k * (((O e.1 k (s e.1).val) e.2 : ℝ) : ℂ),
    continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj e.2).continuous.comp
        ((O e.1 k).continuous.comp (continuous_subtypeVal.comp (continuous_apply e.1))))))⟩

theorem sum_mul_coordinate (x y : SpinSpace N) :
    ∑ a, ((x a : ℝ) : ℂ) * ((y a : ℝ) : ℂ) = (⟪x, y⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_mul]
  congr 1
  exact mul_comm _ _

theorem gram_feature {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (γ δ : B → Fin m → ℂ)
    (O P : B → Fin m → SpinSpace N →L[ℝ] SpinSpace N) (s t : B → Spin N) :
    gram (feature β γ O) (feature β δ P) (s, t) =
      β * ∑ x, ∑ k, ∑ l, conj (γ x k) * δ x l * (⟪O x k (s x).val, P x l (t x).val⟫_ℝ : ℂ) := by
  change ∑ e : B × Fin N, conj ((Real.sqrt β : ℂ) * ∑ k, γ e.1 k *
      (((O e.1 k (s e.1).val) e.2 : ℝ) : ℂ)) * ((Real.sqrt β : ℂ) * ∑ l, δ e.1 l *
      (((P e.1 l (t e.1).val) e.2 : ℝ) : ℂ)) = _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hb : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = β := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  have ha (a : Fin N) : conj ((Real.sqrt β : ℂ) * ∑ k, γ x k * (((O x k (s x).val) a : ℝ) : ℂ)) *
      ((Real.sqrt β : ℂ) * ∑ l, δ x l * (((P x l (t x).val) a : ℝ) : ℂ)) =
      β * ∑ k, ∑ l, conj (γ x k) * δ x l *
        ((((O x k (s x).val) a : ℝ) : ℂ) * (((P x l (t x).val) a : ℝ) : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, map_sum, mul_mul_mul_comm, hb, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp only [ha, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum, sum_mul_coordinate]

/-- The exponent between two layers whose spins are turned by angles depending
on the site. -/
def exponent (β : ℝ) (T : B → Turn N) (t : B → ℂ) : C((B → Spin N) × (B → Spin N), ℂ) :=
  ⟨fun p => β * ∑ x, (T x).link (t x) (p.1 x).val (p.2 x).val, by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
    have h1 : Continuous fun p : (B → Spin N) × (B → Spin N) => (p.1 x).val :=
      continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst)
    have h2 : Continuous fun p : (B → Spin N) × (B → Spin N) => (p.2 x).val :=
      continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)
    exact ((Complex.continuous_ofReal.comp (h1.inner h2)).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (((T x).op.continuous.comp h1).inner
        ((T x).op.continuous.comp h2))))).sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (h1.inner ((T x).op.continuous.comp h2))))⟩

theorem exponent_apply (β : ℝ) (T : B → Turn N) (t : B → ℂ) (s u : B → Spin N) :
    exponent β T t (s, u) = β * ∑ x, (T x).link (t x) (s x).val (u x).val := rfl

/-- The features of a turn at a complex angle. -/
def wave (β : ℝ) (T : B → Turn N) (t : B → ℂ) : B × Fin N → C(B → Spin N, ℂ) :=
  feature β (fun x => ![1, -Complex.cosh (t x / 2), -Complex.I * Complex.sinh (t x / 2)])
    (fun x => ![ContinuousLinearMap.id ℝ _ + (T x).op.comp (T x).op, (T x).op.comp (T x).op,
      (T x).op])

theorem gram_wave {β : ℝ} (hβ : 0 ≤ β) (T : B → Turn N) (t u r : B → ℂ)
    (hc : ∀ x, conj (Complex.cosh (t x / 2)) * Complex.cosh (u x / 2) +
      conj (Complex.sinh (t x / 2)) * Complex.sinh (u x / 2) = Complex.cosh (r x))
    (hs : ∀ x, conj (Complex.cosh (t x / 2)) * Complex.sinh (u x / 2) +
      conj (Complex.sinh (t x / 2)) * Complex.cosh (u x / 2) = Complex.sinh (r x)) :
    gram (wave β T t) (wave β T u) = exponent β T r := by
  ext p
  rw [wave, wave, gram_feature hβ, exponent_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let a := (p.1 x).val
  let b := (p.2 x).val
  have h1 : ⟪a + (T x).op ((T x).op a), b + (T x).op ((T x).op b)⟫_ℝ =
      ⟪a, b⟫_ℝ - ⟪(T x).op a, (T x).op b⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, (T x).inner_square_square,
      (T x).inner_op_op a b, (T x).skew, (T x).skew]
    ring
  have h2 : ⟪a + (T x).op ((T x).op a), (T x).op ((T x).op b)⟫_ℝ = 0 := by
    rw [inner_add_left, (T x).inner_square_square, (T x).inner_op_op]
    ring
  have h3 : ⟪a + (T x).op ((T x).op a), (T x).op b⟫_ℝ = 0 := by
    rw [inner_add_left, (T x).inner_square_op]
    ring
  have h4 : ⟪(T x).op ((T x).op a), b + (T x).op ((T x).op b)⟫_ℝ = 0 := by
    rw [inner_add_right, (T x).inner_square_square, (T x).skew]
    ring
  have h5 : ⟪(T x).op a, b + (T x).op ((T x).op b)⟫_ℝ = 0 := by
    rw [inner_add_right, (T x).inner_op_square, (T x).skew]
    ring
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_one, map_neg, map_mul, Complex.conj_I]
  change 1 * 1 * ((⟪a + (T x).op ((T x).op a), b + (T x).op ((T x).op b)⟫_ℝ : ℝ) : ℂ) +
      1 * _ * ((⟪a + (T x).op ((T x).op a), (T x).op ((T x).op b)⟫_ℝ : ℝ) : ℂ) +
      1 * _ * ((⟪a + (T x).op ((T x).op a), (T x).op b⟫_ℝ : ℝ) : ℂ) +
      (_ * ((⟪(T x).op ((T x).op a), b + (T x).op ((T x).op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪(T x).op ((T x).op a), (T x).op ((T x).op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪(T x).op ((T x).op a), (T x).op b⟫_ℝ : ℝ) : ℂ)) +
      (_ * ((⟪(T x).op a, b + (T x).op ((T x).op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪(T x).op a, (T x).op ((T x).op b)⟫_ℝ : ℝ) : ℂ) +
        _ * ((⟪(T x).op a, (T x).op b⟫_ℝ : ℝ) : ℂ)) = (T x).link (r x) a b
  rw [h1, h2, h3, h4, h5, (T x).inner_square_square, (T x).inner_square_op, (T x).inner_op_square,
    Turn.link, ← hc, ← hs]
  push_cast
  linear_combination (-(conj (Complex.sinh (t x / 2)) * Complex.sinh (u x / 2)) *
    ((⟪(T x).op a, (T x).op b⟫_ℝ : ℝ) : ℂ)) * Complex.I_mul_I

theorem conj_half (z : ℂ) : conj z / 2 = conj (z / 2) := by
  rw [map_div₀, Complex.conj_ofNat]

/-- Conjugate parameters give the holomorphic exponent. -/
theorem gram_wave_conj {β : ℝ} (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℂ) :
    gram (wave β T fun x => conj (t x)) (wave β T t) = exponent β T t := by
  refine gram_wave hβ T _ _ _ (fun x => ?_) fun x => ?_
  all_goals rw [conj_half, Complex.cosh_conj, Complex.sinh_conj, Complex.conj_conj, Complex.conj_conj]
  · rw [← sq, ← sq, ← Complex.cosh_two_mul, mul_div_cancel₀ _ (two_ne_zero' ℂ)]
  · rw [mul_comm (Complex.sinh _), ← two_mul, ← mul_assoc, mul_right_comm,
      ← Complex.sinh_two_mul, mul_div_cancel₀ _ (two_ne_zero' ℂ)]

/-- Equal parameters give the exponent at the real part. -/
theorem gram_wave_self {β : ℝ} (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℂ) :
    gram (wave β T t) (wave β T t) = exponent β T fun x => ((t x).re : ℂ) := by
  have h (z : ℂ) : conj (z/2) + z/2 = (z.re : ℂ) := by
    rw [add_comm, Complex.add_conj]
    push_cast
    rw [Complex.div_ofNat_re]
    push_cast
    ring
  refine gram_wave hβ T _ _ _ (fun x => ?_) fun x => ?_
  all_goals rw [← Complex.cosh_conj, ← Complex.sinh_conj, ← h]
  · rw [Complex.cosh_add]
  · rw [Complex.sinh_add]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
