module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Parts

/-! Two inequalities for the first coefficients of real-rooted polynomials which stay
valid when the constant term vanishes, traceaxis/pole.md (2). The first is the second
coefficient of `|p (I * t)| ^ 2`. The second is the first Hankel determinant of the
quotient `q / p = ∑ d a / (X - a)` with nonnegative residues, multiplied by `p 0 ^ 4`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open Polynomial
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole (Resolves blade mul_blade)

variable {p q : ℝ[X]}

/-- The second coefficient of the square on the imaginary axis. -/
def square (c : ℕ → ℝ) : ℝ := c 2 ^ 2 - 2 * c 1 * c 3 + 2 * c 0 * c 4

theorem coeff_step (r : ℝ) (p : ℝ[X]) :
    ((X - C r) * p).coeff 0 = -r * p.coeff 0 ∧
      ∀ n, ((X - C r) * p).coeff (n + 1) = p.coeff n - r * p.coeff (n + 1) := by
  refine ⟨by simp [mul_coeff_zero], fun n => ?_⟩
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

theorem square_nonneg (hs : p.Splits) : 0 ≤ square p.coeff := by
  have h : 0 ≤ p.coeff 1 ^ 2 - 2 * p.coeff 0 * p.coeff 2 ∧ 0 ≤ square p.coeff := by
    rw [hs.eq_prod_roots]
    generalize p.roots = R
    have hr : 0 ≤ ((R.map fun a => X - C a).prod.coeff 1 ^ 2 - 2 * (R.map fun a => X - C a).prod.coeff 0 *
        (R.map fun a => X - C a).prod.coeff 2) ∧ 0 ≤ square (R.map fun a => X - C a).prod.coeff := by
      induction R using Multiset.induction_on with
      | empty => simp [square, coeff_one]
      | cons r R ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        set u := (R.map fun a => X - C a).prod
        obtain ⟨h0, h⟩ := coeff_step r u
        obtain ⟨h1, h2⟩ := ih
        simp only [square] at h2 ⊢
        rw [h0, h 0, h 1, h 2, h 3]
        constructor
        · nlinarith [sq_nonneg (u.coeff 0), mul_nonneg (sq_nonneg r) h1]
        · nlinarith [mul_nonneg (sq_nonneg r) h2]
    simp only [square, coeff_C_mul] at hr ⊢
    constructor
    · nlinarith [mul_nonneg (sq_nonneg p.leadingCoeff) hr.1]
    · nlinarith [mul_nonneg (sq_nonneg p.leadingCoeff) hr.2]
  exact h.2

/-- The first Hankel determinant of a quotient, without denominators. -/
def hankel (c d : ℕ → ℝ) : ℝ :=
  d 0 * d 1 * c 1 * c 2 - d 0 * d 2 * c 1 ^ 2 + d 0 ^ 2 * c 1 * c 3 - d 0 ^ 2 * c 2 ^ 2 +
    c 0 * (d 1 * d 2 * c 1 + 2 * d 0 * d 2 * c 2 - d 0 * d 3 * c 1 - d 1 ^ 2 * c 2 -
      d 0 * d 1 * c 3) + c 0 ^ 2 * (d 1 * d 3 - d 2 ^ 2)

/-- The coefficients of the quotient `d / c`, multiplied by powers of `c 0`. -/
def ratio (c : ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun d => d 0
  | 1 => fun d => d 1 * c 0 - c 1 * d 0
  | 2 => fun d => d 2 * c 0 ^ 2 - c 1 * (d 1 * c 0 - c 1 * d 0) - c 2 * c 0 * d 0
  | _ => fun d => d 3 * c 0 ^ 3 - c 1 * (d 2 * c 0 ^ 2 - c 1 * (d 1 * c 0 - c 1 * d 0) -
      c 2 * c 0 * d 0) - c 2 * c 0 * (d 1 * c 0 - c 1 * d 0) - c 3 * c 0 ^ 2 * d 0

theorem hankel_eq (c d : ℕ → ℝ) :
    c 0 ^ 2 * hankel c d = ratio c 1 d * ratio c 3 d - ratio c 2 d ^ 2 := by
  simp only [hankel, ratio]
  ring

theorem ratio_blade {a : ℝ} (ha : p.IsRoot a) (h0 : p.coeff 0 ≠ 0) :
    ratio p.coeff 1 (blade p a).coeff = -a⁻¹ ^ 2 * p.coeff 0 ^ 2 ∧
      ratio p.coeff 2 (blade p a).coeff = -a⁻¹ ^ 3 * p.coeff 0 ^ 3 ∧
      ratio p.coeff 3 (blade p a).coeff = -a⁻¹ ^ 4 * p.coeff 0 ^ 4 := by
  obtain ⟨h1, h⟩ := coeff_step a (blade p a)
  rw [mul_blade ha] at h1 h
  have hn : a ≠ 0 := by
    rintro rfl
    exact h0 (by rw [h1]; simp)
  simp only [ratio]
  rw [h 0, h 1, h 2, h1]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem ratio_sum (c : ℕ → ℝ) (S : Finset ℝ) (w : ℝ → ℝ) (b : ℝ → ℕ → ℝ) (n : ℕ) :
    ratio c n (fun m => ∑ a ∈ S, w a * b a m) = ∑ a ∈ S, w a * ratio c n (b a) := by
  have hs (r : ℝ) (m : ℕ) : r * ∑ a ∈ S, w a * b a m = ∑ a ∈ S, w a * (r * b a m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have he (n : ℕ) (r : Fin 4 → ℝ) (hr : ∀ d, ratio c n d = ∑ l, r l * d l) :
      ratio c n (fun m => ∑ a ∈ S, w a * b a m) = ∑ a ∈ S, w a * ratio c n (b a) := by
    simp only [hr, hs]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  match n with
  | 0 => rfl
  | 1 => exact he 1 ![-c 1, c 0, 0, 0] fun d => by simp [ratio, Fin.sum_univ_four]; ring
  | 2 =>
    exact he 2 ![c 1 ^ 2 - c 2 * c 0, -(c 1 * c 0), c 0 ^ 2, 0] fun d => by
      simp [ratio, Fin.sum_univ_four]; ring
  | n + 3 =>
    exact he (n + 3) ![-c 1 ^ 3 + 2 * c 1 * c 2 * c 0 - c 3 * c 0 ^ 2, c 1 ^ 2 * c 0 - c 2 * c 0 ^ 2,
      -(c 1 * c 0 ^ 2), c 0 ^ 3] fun d => by simp [ratio, Fin.sum_univ_four]; ring

theorem hankel_nonneg (h : Resolves p q) (h0 : p.coeff 0 ≠ 0) : 0 ≤ hankel p.coeff q.coeff := by
  obtain ⟨w, hw, he⟩ := h
  have hc : q.coeff = fun m => ∑ a ∈ p.roots.toFinset, w a * (blade p a).coeff m := by
    funext m
    rw [he, finsetSum_coeff]
    simp only [coeff_C_mul]
  have hr (n : ℕ) (f : ℝ → ℝ) (hf : ∀ a ∈ p.roots.toFinset, ratio p.coeff n (blade p a).coeff = f a) :
      ratio p.coeff n q.coeff = ∑ a ∈ p.roots.toFinset, w a * f a := by
    rw [hc, ratio_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hf a ha]
  have hb (a) (ha : a ∈ p.roots.toFinset) :=
    ratio_blade (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)) h0
  refine nonneg_of_mul_nonneg_right (a := p.coeff 0 ^ 2) ?_ (by positivity)
  rw [hankel_eq, hr 1 _ fun a ha => (hb a ha).1, hr 2 _ fun a ha => (hb a ha).2.1,
    hr 3 _ fun a ha => (hb a ha).2.2, sub_nonneg]
  have hq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul p.roots.toFinset
    (r := fun a => w a * (-a⁻¹ ^ 3 * p.coeff 0 ^ 3))
    (f := fun a => w a * (a⁻¹ ^ 2 * p.coeff 0 ^ 2)) (g := fun a => w a * (a⁻¹ ^ 4 * p.coeff 0 ^ 4))
    (fun a ha => mul_nonneg (hw a ha) (by positivity))
    (fun a ha => mul_nonneg (hw a ha) (by positivity)) fun a _ => le_of_eq (by ring)
  refine hq.trans_eq ?_
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem continuous_square : Continuous square := by
  unfold square
  fun_prop

theorem continuous_hankel : Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) => hankel p.1 p.2 := by
  unfold hankel
  fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
